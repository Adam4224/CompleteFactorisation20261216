-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0567
public import DZ436.P0575
public import DZ436.P0560
public import DZ436.P0394
public import DZ436.P0586
public import DZ436.P0600
public import DZ436.P0545
public import DZ436.P0572
public import DZ436.P0484
public import DZ436.P0535
public import DZ436.P0388
public import DZ436.P0395
public import DZ436.P0362
public import DZ436.P0503
public import DZ436.P0349
public import DZ436.P0366
public import DZ436.P0442
public import DZ436.P0595
public import DZ436.P0300
public import DZ436.P0385
public import DZ436.P0338
public import DZ436.P0318
public import DZ436.P0558

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CuspCollars.CommutatorWordSupport
section







noncomputable section
open scoped Classical NumberField Topology Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth
open KPGlobalResidualConstruction KPLiteralChamber
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming rightCoordinates_nonzero → rightCoordinates_nonzero
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
local notation "G" => KPGlobalTorusFunctionData.G F ζ hζ
abbrev MatrixProduct (F : Type) [Field F] [NumberField F] :=
  NumberField.InfinitePlace F → Matrix (Fin 2) (Fin 2) ℂ

def invertibleProducts : Set (MatrixProduct F) := {m | ∀ w, (m w).det ≠ 0}

def matrixPullback (f : G → ℂ) (g : G) (m : MatrixProduct F) : ℂ :=
  if hm : m ∈ invertibleProducts then f (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (fun w => Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero (m w) (hm w))))
  else 0

 theorem invertibleProducts_open : IsOpen (invertibleProducts (F := F)) := by
  have he : invertibleProducts (F := F) = ⋂ w, {m : MatrixProduct F | (m w).det ≠ 0} := by
    ext m; simp [invertibleProducts]
  rw [he]
  exact isOpen_iInter_of_finite (fun w => isOpen_ne.preimage (by fun_prop))

theorem matrixPullback_smooth (f : G → ℂ)
    (hf : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => f (a * archChart F ζ hζ x)) (archDomain F)) (g : G) :
    ContDiffOn ℝ (⊤ : ℕ∞) (matrixPullback f g) (invertibleProducts (F := F)) := by
  apply contDiffOn_of_locally_contDiffOn
  intro a ha
  let A := fun w => Matrix.GeneralLinearGroup.mkOfDetNeZero (a w) (ha w)
  let M := fun (m : MatrixProduct F) w => ((A w)⁻¹).val * m w
  let O := invertibleProducts (F := F) ∩ {m | ∀ w, M m w 1 1 ≠ 0}
  let q := fun (m : MatrixProduct F) w => rightCoordinates (M m w)
  have hM (w) : ContDiff ℝ (⊤ : ℕ∞) (fun m : MatrixProduct F => M m w) := by
    apply contDiff_pi.mpr; intro i
    apply contDiff_pi.mpr; intro j
    simp only [M, Matrix.mul_apply]
    apply ContDiff.sum; intro k _
    exact contDiff_const.mul
      ((ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).contDiff.comp
        ((ContinuousLinearMap.proj k : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 2 → ℂ).contDiff.comp
          (ContinuousLinearMap.proj w : MatrixProduct F →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff))
  have hentry (w) (i j : Fin 2) :
      ContDiff ℝ (⊤ : ℕ∞) (fun m : MatrixProduct F => M m w i j) := by
    exact (contDiff_pi.mp (contDiff_pi.mp (hM w) i)) j
  have hO : IsOpen O := by
    apply invertibleProducts_open.inter
    have he : {m : MatrixProduct F | ∀ w, M m w 1 1 ≠ 0} =
        ⋂ w, {m : MatrixProduct F | M m w 1 1 ≠ 0} := by ext m; simp
    rw [he]
    exact isOpen_iInter_of_finite (fun w => isOpen_ne.preimage (hentry w 1 1).continuous)
  have hMa (w) : M a w = 1 := by
    change ((A w)⁻¹).val * (A w).val = 1
    exact congrArg Units.val (inv_mul_cancel (A w))
  have haO : a ∈ O := by
    exact ⟨ha, fun w => by rw [hMa]; simp⟩
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) q O := by
    apply contDiffOn_pi.mpr; intro w
    apply contDiffOn_pi.mpr; intro i
    have hn : ∀ m ∈ O, M m w 1 1 ≠ 0 := fun _ hm => hm.2 w
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fun m : MatrixProduct F => (M m w).det) := by
      simp only [Matrix.det_fin_two]
      exact ((hentry w 0 0).mul (hentry w 1 1)).sub ((hentry w 0 1).mul (hentry w 1 0))
    fin_cases i <;> simp [q, rightCoordinates]
    · simpa only [div_eq_mul_inv] using! (hentry w 0 1).contDiffOn.mul ((hentry w 1 1).contDiffOn.inv hn)
    · simpa only [div_eq_mul_inv] using! hd.contDiffOn.mul
        (((hentry w 1 1).pow 2).contDiffOn.inv (fun m hm => pow_ne_zero _ (hn m hm)))
    · simpa only [div_eq_mul_inv] using! (hentry w 1 0).contDiffOn.mul ((hentry w 1 1).contDiffOn.inv hn)
  have hqD : Set.MapsTo q O (archDomain F) := by
    intro m hm w
    let B := Matrix.GeneralLinearGroup.mkOfDetNeZero (m w) (hm.1 w)
    exact rightCoordinates_nonzero ((A w)⁻¹ * B) (hm.2 w)
  let b : G := g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
    (fun w => Matrix.ProjGenLinGroup.mk (A w))
  have hs := (hf b).comp hq hqD
  refine ⟨O, hO, haO, (hs.mono Set.inter_subset_right).congr ?_⟩
  intro m hm
  change m ∈ invertibleProducts ∧ m ∈ O at hm
  change matrixPullback f g m = f (b * archChart F ζ hζ (q m))
  dsimp only [b]
  rw [matrixPullback, dite_eq_left hm.1, right_insertion]
  rw [mul_assoc, ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
  congr 3
  funext w
  let B := Matrix.GeneralLinearGroup.mkOfDetNeZero (m w) (hm.1 w)
  change Matrix.ProjGenLinGroup.mk B =
    Matrix.ProjGenLinGroup.mk (A w) * Matrix.ProjGenLinGroup.mk (rightMatrix (q m w))
  rw [show q m w = rightCoordinates (((A w)⁻¹ * B).val) from rfl,
    rightCoordinates_reconstruct ((A w)⁻¹ * B) (hm.2.2 w), ← map_mul]
  simp

open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming native_flow_single → native_flow_single

def productRightDerivative (b : KPSmoothActualFlowData.B F)
    (f : MatrixProduct F → ℂ) (m : MatrixProduct F) : ℂ :=
  deriv (fun t : ℝ => f (Function.update m b.1
    (m b.1 * NormedSpace.exp ((t : ℂ) • KPSmoothActualFlowData.basisMatrix b.2)))) 0

 theorem matrixPullback_at_units (f : G → ℂ) (g : G)
    (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    matrixPullback f g (fun w => (a w).val) =
      f (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (a w))) := by
  have ha : (fun w => (a w).val) ∈ invertibleProducts (F := F) :=
    fun w => Matrix.GeneralLinearGroup.det_ne_zero (a w)
  rw [matrixPullback, dite_eq_left ha]
  congr 3
  funext w
  congr 1
  exact Units.ext rfl

theorem matrixPullback_rightDerivative (b : KPSmoothActualFlowData.B F)
    (f : G → ℂ) (g : G)
    (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    matrixPullback (KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 f) g
      (fun w => (a w).val) =
    productRightDerivative b (matrixPullback f g) (fun w => (a w).val) := by
  rw [matrixPullback_at_units]
  unfold KPMsGreenFlux.rightDerivative productRightDerivative
  apply congrArg (fun q : ℝ → ℂ => deriv q 0)
  funext t
  let e := KPSmoothActualFlowData.matrixExponential ((t : ℂ) • KPSmoothActualFlowData.basisMatrix b.2)
  have hmat : Function.update (fun w => (a w).val) b.1
      ((a b.1).val * NormedSpace.exp ((t : ℂ) • KPSmoothActualFlowData.basisMatrix b.2)) =
      fun w => ((Function.update a b.1 (a b.1 * e)) w).val := by
    funext w
    by_cases hw : w = b.1 <;> simp [hw, e, KPSmoothActualFlowData.matrixExponential]
  rw [hmat, matrixPullback_at_units, native_flow_single F]
  rw [mul_assoc, ← (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1]
  congr 3
  funext w
  by_cases hw : w = b.1
  · subst w
    simp only [Pi.mul_apply, Function.update_self, map_mul]
    rfl
  · simp only [Pi.mul_apply, Function.update_of_ne hw, mul_one]

def productRightWord : List (KPSmoothActualFlowData.B F) →
    (MatrixProduct F → ℂ) → MatrixProduct F → ℂ
  | [], f => f
  | b :: w, f => productRightDerivative b (productRightWord w f)

theorem matrixPullback_rightWord (w : List (KPSmoothActualFlowData.B F))
    (f : G → ℂ) (g : G)
    (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    matrixPullback (w.foldr (fun b h =>
      KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 h) f) g
      (fun v => (a v).val) =
    productRightWord w (matrixPullback f g) (fun v => (a v).val) := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    rw [List.foldr_cons, matrixPullback_rightDerivative]
    unfold productRightWord productRightDerivative
    apply congrArg (fun q : ℝ → ℂ => deriv q 0)
    funext t
    let e := KPSmoothActualFlowData.matrixExponential ((t : ℂ) • KPSmoothActualFlowData.basisMatrix b.2)
    have hmat : Function.update (fun v => (a v).val) b.1
        ((a b.1).val * NormedSpace.exp ((t : ℂ) • KPSmoothActualFlowData.basisMatrix b.2)) =
        fun v => ((Function.update a b.1 (a b.1 * e)) v).val := by
      funext v
      by_cases hv : v = b.1 <;> simp [hv, e, KPSmoothActualFlowData.matrixExponential]
    rw [hmat]
    exact ih _

open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming exp_path_hasDeriv → exp_path_hasDeriv

 def productField (b : KPSmoothActualFlowData.B F) : MatrixProduct F →L[ℝ] MatrixProduct F :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m => Pi.single b.1 (m b.1 * KPSmoothActualFlowData.basisMatrix b.2)
      map_add' := by
        intro m n; ext v i j
        by_cases hv : v = b.1 <;> simp [hv, Matrix.add_mul]
      map_smul' := by
        intro r m; ext v i j
        by_cases hv : v = b.1 <;> simp [hv] }

 theorem product_path_hasDeriv (b : KPSmoothActualFlowData.B F) (m : MatrixProduct F) :
    HasDerivAt (fun t : ℝ => Function.update m b.1
      (m b.1 * NormedSpace.exp ((t : ℂ) • KPSmoothActualFlowData.basisMatrix b.2)))
      (productField b m) 0 := by
  apply hasDerivAt_pi.mpr
  intro v
  by_cases hv : v = b.1
  · subst v
    simpa [productField] using exp_path_hasDeriv (m b.1) (KPSmoothActualFlowData.basisMatrix b.2)
  · simpa [hv, productField] using (hasDerivAt_const (0 : ℝ) (m v))

 theorem productRightDerivative_eq_fderiv (b : KPSmoothActualFlowData.B F)
    (f : MatrixProduct F → ℂ) (m : MatrixProduct F) (hf : DifferentiableAt ℝ f m) :
    productRightDerivative b f m = fderiv ℝ f m (productField b m) := by
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (product_path_hasDeriv b m)
    (by simp)).deriv

 theorem productRightDerivative_smooth (b : KPSmoothActualFlowData.B F)
    (f : MatrixProduct F → ℂ) {O : Set (MatrixProduct F)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (productRightDerivative b f) O := by
  apply ((hf.fderiv_of_isOpen hO (m := (⊤ : ℕ∞)) (by simp)).clm_apply
    (productField b).contDiff.contDiffOn).congr
  intro m hm
  exact productRightDerivative_eq_fderiv b f m
    ((hf.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hm))

private theorem productRightDerivative_twice (b c : KPSmoothActualFlowData.B F)
    (f : MatrixProduct F → ℂ) {O : Set (MatrixProduct F)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (m : MatrixProduct F) (hm : m ∈ O) :
    productRightDerivative b (productRightDerivative c f) m =
      fderiv ℝ (fderiv ℝ f) m (productField b m) (productField c m) +
        fderiv ℝ f m (productField c (productField b m)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) m :=
    ((hf.fderiv_of_isOpen hO (m := (⊤ : ℕ∞)) (by simp)).differentiableOn
      (by simp)).differentiableAt (hO.mem_nhds hm)
  have he : productRightDerivative c f =ᶠ[𝓝 m]
      (fun n => fderiv ℝ f n (productField c n)) := by
    filter_upwards [hO.mem_nhds hm] with n hn
    exact productRightDerivative_eq_fderiv c f n
      ((hf.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hn))
  have hh := hd.hasFDerivAt.clm_apply (productField c).hasFDerivAt
  rw [productRightDerivative_eq_fderiv b _ m
    (hh.differentiableAt.congr_of_eventuallyEq he), he.fderiv_eq]
  have heq := congrArg (fun D : MatrixProduct F →L[ℝ] ℂ => D (productField b m)) hh.fderiv
  exact heq.trans (by simp only [add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]; ring)

theorem productRightDerivative_commute_distinct_places
    (b c : KPSmoothActualFlowData.B F) (hbc : b.1 ≠ c.1)
    (f : MatrixProduct F → ℂ) {O : Set (MatrixProduct F)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (m : MatrixProduct F) (hm : m ∈ O) :
    productRightDerivative b (productRightDerivative c f) m =
      productRightDerivative c (productRightDerivative b f) m := by
  rw [productRightDerivative_twice b c f hO hf m hm,
    productRightDerivative_twice c b f hO hf m hm]
  have hz : productField c (productField b m) = 0 ∧
      productField b (productField c m) = 0 := by
    constructor <;> ext v i j <;> simp [productField, hbc, hbc.symm]
  simp only [hz.1, hz.2, map_zero, add_zero]
  exact ((hf.contDiffAt (hO.mem_nhds hm)).isSymmSndFDerivAt (by simp)).eq _ _

end DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.Casimir.RightWordCommutation
section






noncomputable section
open scoped Classical NumberField Topology Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth

open KPGlobalResidualConstruction

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
local notation "G" => KPGlobalTorusFunctionData.G F ζ hζ

open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth renaming invertibleProducts_open → invertibleProducts_open
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth renaming matrixPullback_at_units → matrixPullback_at_units
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth renaming productField → productField
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth renaming product_path_hasDeriv → product_path_hasDeriv
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth renaming productRightDerivative_eq_fderiv → productRightDerivative_eq_fderiv
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth renaming productRightDerivative_smooth → productRightDerivative_smooth
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming matrixRightDerivative → matrixRightDerivative
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming rightOmega → rightOmega
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming matrix_omega_right_commutes → matrix_omega_right_commutes
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming matrixRightDerivative_eq_fderiv → matrixRightDerivative_eq_fderiv
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming matrixRightDerivative_smooth → matrixRightDerivative_smooth
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming matrix_omega_smooth → matrix_omega_smooth
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming six_flow_pauli_normalization → six_flow_pauli_normalization
local notation "MP" => MatrixProduct F
local notation "B" => KPSmoothActualFlowData.B F
local notation "O" => invertibleProducts (F := F)
local notation "R" => productRightDerivative (F := F)

 def slotCasimir (v : NumberField.InfinitePlace F) (f : MP → ℂ) : MP → ℂ :=
  fun m => -((1 : ℂ) / 4) *
    (R (v,0) (R (v,0) f) m - R (v,1) (R (v,1) f) m +
    2 * (R (v,2) (R (v,4) f) m + R (v,4) (R (v,2) f) m -
      R (v,3) (R (v,5) f) m - R (v,5) (R (v,3) f) m))

private theorem R_smooth (b : B) (f : MP → ℂ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (R b f) O :=
  productRightDerivative_smooth b f invertibleProducts_open hf

private theorem slot_smooth (v : NumberField.InfinitePlace F) (f : MP → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) : ContDiffOn ℝ (⊤ : ℕ∞) (slotCasimir v f) O := by
  unfold slotCasimir
  exact contDiffOn_const.mul (((R_smooth _ _ (R_smooth _ _ hf)).sub
    (R_smooth _ _ (R_smooth _ _ hf))).add (contDiffOn_const.mul
    ((((R_smooth _ _ (R_smooth _ _ hf)).add (R_smooth _ _ (R_smooth _ _ hf))).sub
      (R_smooth _ _ (R_smooth _ _ hf))).sub (R_smooth _ _ (R_smooth _ _ hf)))))

private theorem R_congr (b : B) {f h : MP → ℂ} (he : Set.EqOn f h O)
    {m : MP} (hm : m ∈ O) : R b f m = R b h m := by
  unfold productRightDerivative
  apply Filter.EventuallyEq.deriv_eq
  have hp := (product_path_hasDeriv b m).continuousAt
  have h0 : Function.update m b.1 (m b.1 * NormedSpace.exp
      (((0 : ℝ) : ℂ) • KPSmoothActualFlowData.basisMatrix b.2)) = m := by simp
  have hN : ∀ᶠ n in 𝓝 m, n ∈ O := invertibleProducts_open.mem_nhds hm
  have ht : ∀ᶠ (t : ℝ) in 𝓝 (0 : ℝ), Function.update m b.1 (m b.1 * NormedSpace.exp
      ((t : ℂ) • KPSmoothActualFlowData.basisMatrix b.2)) ∈ O := by
    apply hp.eventually
    simpa only [h0] using hN
  filter_upwards [ht] with t ht
  exact he ht

 theorem slice_smooth (v : NumberField.InfinitePlace F) (m : MP) (hm : m ∈ O)
    (f : MP → ℂ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun a => f (Function.update m v a))
      {a : Matrix (Fin 2) (Fin 2) ℂ | a.det ≠ 0} := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (Function.update m v) := by
    apply contDiff_pi.mpr
    intro w
    by_cases hw : w = v <;> simp [hw] <;> fun_prop
  apply hf.comp hs.contDiffOn
  intro a ha w
  by_cases hw : w = v
  · simpa [hw] using ha
  · simpa [hw] using hm w

private theorem slice_R (v : NumberField.InfinitePlace F) (j : Fin 6) (f : MP → ℂ)
    (m : MP) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    R (v,j) f (Function.update m v a) =
      matrixRightDerivative (KPSmoothActualFlowData.basisMatrix j)
        (fun a => f (Function.update m v a)) a := by
  unfold productRightDerivative matrixRightDerivative
  simp

private theorem slice_slot (v : NumberField.InfinitePlace F) (f : MP → ℂ)
    (m : MP) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    slotCasimir v f (Function.update m v a) =
      -((1 : ℂ)/4) *
      (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 0)
        (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 0) (fun a => f (Function.update m v a))) a -
       matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 1)
        (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 1) (fun a => f (Function.update m v a))) a +
       2 * (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 2)
        (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 4) (fun a => f (Function.update m v a))) a +
        matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 4)
        (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 2) (fun a => f (Function.update m v a))) a -
        matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 3)
        (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 5) (fun a => f (Function.update m v a))) a -
        matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 5)
        (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix 3) (fun a => f (Function.update m v a))) a)) := by
  unfold slotCasimir
  simp_rw [slice_R]

private theorem R_add (b : B) (f h : MP → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h O)
    (m : MP) (hm : m ∈ O) : R b (fun n => f n + h n) m = R b f m + R b h m := by
  have hd := (hf.differentiableOn (by simp)).differentiableAt (invertibleProducts_open.mem_nhds hm)
  have he := (hh.differentiableOn (by simp)).differentiableAt (invertibleProducts_open.mem_nhds hm)
  change R b (f + h) m = _
  rw [productRightDerivative_eq_fderiv _ _ _ (hd.add he), fderiv_add hd he,
    productRightDerivative_eq_fderiv _ _ _ hd, productRightDerivative_eq_fderiv _ _ _ he]
  rfl

private theorem R_sub (b : B) (f h : MP → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h O)
    (m : MP) (hm : m ∈ O) : R b (fun n => f n - h n) m = R b f m - R b h m := by
  have hd := (hf.differentiableOn (by simp)).differentiableAt (invertibleProducts_open.mem_nhds hm)
  have he := (hh.differentiableOn (by simp)).differentiableAt (invertibleProducts_open.mem_nhds hm)
  change R b (f - h) m = _
  rw [productRightDerivative_eq_fderiv _ _ _ (hd.sub he), fderiv_sub hd he,
    productRightDerivative_eq_fderiv _ _ _ hd, productRightDerivative_eq_fderiv _ _ _ he]
  rfl

private theorem R_mul (b : B) (c : ℂ) (f : MP → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (m : MP) (hm : m ∈ O) :
    R b (fun n => c * f n) m = c * R b f m := by
  have hd := (hf.differentiableOn (by simp)).differentiableAt (invertibleProducts_open.mem_nhds hm)
  rw [productRightDerivative_eq_fderiv _ _ _ (hd.const_mul c), fderiv_const_mul hd c,
    productRightDerivative_eq_fderiv _ _ _ hd]
  rfl

private theorem R_slot_expand (b : B) (v : NumberField.InfinitePlace F) (f : MP → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (m : MP) (hm : m ∈ O) :
    R b (slotCasimir v f) m = -((1 : ℂ) / 4) *
    (R b (R (v,0) (R (v,0) f)) m - R b (R (v,1) (R (v,1) f)) m +
    2 * (R b (R (v,2) (R (v,4) f)) m + R b (R (v,4) (R (v,2) f)) m -
      R b (R (v,3) (R (v,5) f)) m - R b (R (v,5) (R (v,3) f)) m)) := by
  have h2 (i j : Fin 6) := R_smooth (v,i) _ (R_smooth (v,j) _ hf)
  unfold slotCasimir
  rw [R_mul, R_add, R_sub, R_mul, R_sub, R_sub, R_add] <;>
    repeat first | exact hm | exact h2 _ _ | apply ContDiffOn.add |
      apply ContDiffOn.sub | apply ContDiffOn.mul | exact contDiffOn_const

private theorem slot_commute_distinct (b : B) (v : NumberField.InfinitePlace F) (hv : v ≠ b.1)
    (f : MP → ℂ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (m : MP) (hm : m ∈ O) :
    slotCasimir v (R b f) m = R b (slotCasimir v f) m := by
  have hc (i j : Fin 6) : R (v,i) (R (v,j) (R b f)) m = R b (R (v,i) (R (v,j) f)) m := by
    have he : Set.EqOn (R (v,j) (R b f)) (R b (R (v,j) f)) O := by
      intro n hn
      exact productRightDerivative_commute_distinct_places _ _ hv _ invertibleProducts_open hf n hn
    rw [R_congr _ he hm]
    exact productRightDerivative_commute_distinct_places _ _ hv _ invertibleProducts_open (R_smooth _ _ hf) m hm
  rw [R_slot_expand b v f hf m hm]
  unfold slotCasimir
  simp_rw [hc]

 theorem slice_slot_omega (v : NumberField.InfinitePlace F) (f : MP → ℂ)
    (m : MP) (hm : m ∈ O) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O)
    (a : Matrix (Fin 2) (Fin 2) ℂ) (ha : a.det ≠ 0) :
    slotCasimir v f (Function.update m v a) =
      -((1 : ℂ)/2) * rightOmega (fun a => f (Function.update m v a)) a := by
  rw [slice_slot]
  exact six_flow_pauli_normalization _ (isOpen_ne.preimage (by fun_prop))
    (slice_smooth v m hm f hf) a ha

private theorem slot_commute_same (v : NumberField.InfinitePlace F) (j : Fin 6)
    (f : MP → ℂ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (m : MP) (hm : m ∈ O) :
    slotCasimir v (R (v,j) f) m = R (v,j) (slotCasimir v f) m := by
  let phi := fun a => f (Function.update m v a)
  let D : Set (Matrix (Fin 2) (Fin 2) ℂ) := {a | a.det ≠ 0}
  have hD : IsOpen D := isOpen_ne.preimage (by fun_prop)
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) phi D := slice_smooth v m hm f hf
  have hs : (fun a => R (v,j) f (Function.update m v a)) = matrixRightDerivative (KPSmoothActualFlowData.basisMatrix j) phi := by
    funext a; exact slice_R v j f m a
  have hm0 : Function.update m v (m v) = m := Function.update_eq_self v m
  have hc := matrix_omega_right_commutes (KPSmoothActualFlowData.basisMatrix j) phi hD hp
    (Matrix.GeneralLinearGroup.mkOfDetNeZero (m v) (hm v)) (hm v)
  change rightOmega (matrixRightDerivative (KPSmoothActualFlowData.basisMatrix j) phi) (m v) =
    matrixRightDerivative (KPSmoothActualFlowData.basisMatrix j) (rightOmega phi) (m v) at hc
  rw [← hm0, slice_slot_omega v _ m hm (R_smooth _ _ hf) _ (hm v), hs, hc, slice_R]
  have he : (fun a => slotCasimir v f (Function.update m v a)) =ᶠ[𝓝 (m v)]
      (fun a => -((1 : ℂ)/2) * rightOmega phi a) := by
    filter_upwards [hD.mem_nhds (hm v)] with a ha
    exact slice_slot_omega v f m hm hf a ha
  have hd1 := (slice_smooth v m hm _ (slot_smooth v f hf)).differentiableOn (by simp)
    |>.differentiableAt (hD.mem_nhds (hm v))
  have hd2 := (matrix_omega_smooth phi hD hp).differentiableOn (by simp)
    |>.differentiableAt (hD.mem_nhds (hm v))
  rw [matrixRightDerivative_eq_fderiv _ _ _ hd1, he.fderiv_eq,
    fderiv_const_mul hd2, matrixRightDerivative_eq_fderiv _ _ _ hd2]
  rfl

 def productCasimir (f : MP → ℂ) : MP → ℂ := fun m => ∑ v, slotCasimir v f m

private theorem R_sum {ι : Type} (u : Finset ι) (b : B) (f : ι → MP → ℂ)
    (hf : ∀ i ∈ u, ContDiffOn ℝ (⊤ : ℕ∞) (f i) O) (m : MP) (hm : m ∈ O) :
    R b (fun n => ∑ i ∈ u, f i n) m = ∑ i ∈ u, R b (f i) m := by
  have hd (i) (hi : i ∈ u) := (hf i hi).differentiableOn (by simp)
    |>.differentiableAt (invertibleProducts_open.mem_nhds hm)
  have hdS := DifferentiableAt.fun_sum hd
  rw [productRightDerivative_eq_fderiv _ _ _ hdS]
  have heq : (fun y => ∑ i ∈ u, f i y) = ∑ i ∈ u, f i := by
    funext y
    simp only [Finset.sum_apply]
  rw [heq, fderiv_sum hd]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [productRightDerivative_eq_fderiv _ _ _ (hd i hi)]

private theorem product_commute (b : B) (f : MP → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (m : MP) (hm : m ∈ O) :
    productCasimir (R b f) m = R b (productCasimir f) m := by
  unfold productCasimir
  rw [R_sum _ _ _ (fun v _ => slot_smooth v f hf) m hm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v = b.1
  · subst v; exact slot_commute_same _ _ f hf m hm
  · exact slot_commute_distinct b v hv f hf m hm

private theorem productWord_smooth (w : List B) (f : MP → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (productRightWord w f) O := by
  induction w with
  | nil => exact hf
  | cons b w ih => exact R_smooth b _ ih

 theorem productWord_congr (w : List B) {f h : MP → ℂ} (he : Set.EqOn f h O) :
    Set.EqOn (productRightWord w f) (productRightWord w h) O := by
  induction w with
  | nil => exact he
  | cons b w ih => intro m hm; exact R_congr b ih hm

private theorem product_word_commute (w : List B) (f : MP → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) :
    Set.EqOn (productCasimir (productRightWord w f)) (productRightWord w (productCasimir f)) O := by
  induction w with
  | nil => intro m hm; rfl
  | cons b w ih =>
    intro m hm
    change productCasimir (R b (productRightWord w f)) m = R b (productRightWord w (productCasimir f)) m
    rw [product_commute _ _ (productWord_smooth w f hf) m hm, R_congr b ih hm]

 theorem matrixPullback_casimir_units (f : G → ℂ) (g : G)
    (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    matrixPullback (KPMsGreenFlux.casimir F ζ hζ f) g (fun v => (a v).val) =
      productCasimir (matrixPullback f g) (fun v => (a v).val) := by
  have h2 (v : NumberField.InfinitePlace F) (i j : Fin 6) :=
    matrixPullback_rightWord [(v,i),(v,j)] f g a
  simp only [List.foldr_cons, List.foldr_nil, productRightWord] at h2
  rw [matrixPullback_at_units]
  unfold KPMsGreenFlux.casimir productCasimir slotCasimir
  apply Finset.sum_congr rfl
  intro v _
  have he (i j : Fin 6) := h2 v i j
  simp only [matrixPullback_at_units] at he
  simp_rw [he]

private theorem matrixPullback_casimir_eqOn (f : G → ℂ) (g : G) :
    Set.EqOn (matrixPullback (KPMsGreenFlux.casimir F ζ hζ f) g)
      (productCasimir (matrixPullback f g)) O := by
  intro m hm
  exact matrixPullback_casimir_units f g (fun v => Matrix.GeneralLinearGroup.mkOfDetNeZero (m v) (hm v))

private theorem native_fold_commute (f : G → ℂ)
    (hf : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f (a * archChart F ζ hζ x)) (archDomain F))
    (w : List B) (g : G) :
    KPMsGreenFlux.casimir F ζ hζ (w.foldr (fun b h => KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 h) f) g =
    w.foldr (fun b h => KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 h)
      (KPMsGreenFlux.casimir F ζ hζ f) g := by
  let a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 := fun _ => 1
  have ha : (fun v => (a v).val) ∈ O := fun v => Matrix.GeneralLinearGroup.det_ne_zero (a v)
  have hp (h : G → ℂ) : matrixPullback h g (fun v => (a v).val) = h g := by
    rw [matrixPullback_at_units]
    have he : (fun v => Matrix.ProjGenLinGroup.mk (a v)) = 1 := by ext v; simp [a]
    rw [he, (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1, mul_one]
  rw [← hp (KPMsGreenFlux.casimir F ζ hζ
    (w.foldr (fun b h => KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 h) f)), matrixPullback_casimir_units]
  have he : Set.EqOn
      (matrixPullback (w.foldr (fun b h => KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 h) f) g)
      (productRightWord w (matrixPullback f g)) O := by
    intro m hm
    exact matrixPullback_rightWord w f g (fun v => Matrix.GeneralLinearGroup.mkOfDetNeZero (m v) (hm v))
  have he2 : Set.EqOn (productCasimir
      (matrixPullback (w.foldr (fun b h => KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 h) f) g))
      (productCasimir (productRightWord w (matrixPullback f g))) O := by
    intro m hm
    unfold productCasimir slotCasimir
    apply Finset.sum_congr rfl
    intro v _
    have h2 (i j : Fin 6) := productWord_congr [(v,i),(v,j)] he hm
    simp only [productRightWord] at h2
    simp_rw [h2]
  rw [he2 ha, product_word_commute w _ (matrixPullback_smooth f hf g) ha]
  rw [← productWord_congr w (matrixPullback_casimir_eqOn f g) ha,
    ← matrixPullback_rightWord, hp]

open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativePositiveChart renaming word_reindex → word_reindex

theorem native_casimir_commutes_word
    (f : G → ℂ)
    (hf : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => f (a * archChart F ζ hζ x)) (archDomain F))
    (w : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
    (g : G) :
    KPMsGreenFlux.casimir F ζ hζ
      (KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w f) g =
    KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w
      (KPMsGreenFlux.casimir F ζ hζ f) g := by
  simp_rw [word_reindex]
  exact native_fold_commute f hf _ g

end DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.DifferentialWordEigenvectors
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy
open KPContActualSphericalRightFieldIdentification KPGlobalResidualConstruction KPLiteralChamber
open KPMsClearedTruncationL2.NativeWordBridge
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming word_smul → word_smul
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
 abbrev eigenvectorWordDerivative := KPSmoothActualFlowData.wordDerivative F ζ hζ

theorem original_word_eigen
    (f : KPSmoothActualFlowData.X F ζ hζ → ℂ)
    (hs : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (a * archChart F ζ hζ x)))
      (archDomain F))
    (eig : ℂ)
    (he : ∀ g, KPMsGreenFlux.casimir F ζ hζ
      (fun a => f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a)) g =
      eig * f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g))
    (w : List (KPSmoothActualFlowData.B F)) (g : KPSmoothActualFlowData.G F ζ hζ) :
    KPMsGreenFlux.casimir F ζ hζ
      (fun a => eigenvectorWordDerivative w f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a)) g =
      eig * eigenvectorWordDerivative w f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
  let W := w.map (wordIndexEquiv F).symm
  let up := fun a => f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a)
  have hW : W.map (wordIndexEquiv F) = w := by simp [W]
  have hw : actualRightWord F ζ hζ W up =
      fun a => eigenvectorWordDerivative w f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a) := by
    funext a
    rw [actualRightWord_eq_wordDerivative, hW]
  rw [← hw]
  rw [KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth.native_casimir_commutes_word up hs W g]
  have hE : KPMsGreenFlux.casimir F ζ hζ up = eig • up := funext he
  rw [hE, word_smul]
  change eig * actualRightWord F ζ hζ W up g = _
  rw [hw]

end DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.DifferentialWords.KFiniteVectors
section







noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.RawWordKFinite
open KPGlobalResidualConstruction KPLiteralChamber KPSmoothActualFlowData
open KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth renaming invertibleProducts_open → invertibleProducts_open
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
local notation "G" => KPGlobalTorusFunctionData.G F ζ hζ

def NativeSmooth (f : G → ℂ) : Prop := ∀ g,
  ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f (g * archChart F ζ hζ x)) (archDomain F)

def expLift (f : G → ℂ) (g : G) (a : LieCoordinates F) : ℂ :=
  f (g * archimedeanInsertion F ζ hζ (exponential F a))

open scoped Matrix.Norms.Operator in
private theorem matrixExpEntry_smooth (v : NumberField.InfinitePlace F) (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun a : LieCoordinates F =>
      NormedSpace.exp (sl2Matrix (fun j => a (v,j))) i j) := by
  letI : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAddCommGroup
  letI : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedSpace
  letI : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
  let L : LieCoordinates F →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun a => sl2Matrix (fun j => a (v,j))
      map_add' := by intro x y; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Matrix] <;> ring
      map_smul' := by intro x y; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Matrix, Complex.real_smul] <;> ring }
  let ev : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hh : ContDiff ℝ (⊤ : ℕ∞) (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) :=
    (show AnalyticOnNhd ℝ (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) Set.univ from fun _ _ => NormedSpace.exp_analytic _).contDiff
  exact ev.toContinuousLinearMap.contDiff.comp (hh.comp L.toContinuousLinearMap.contDiff)

open scoped Matrix.Norms.Elementwise

theorem expLift_smooth (f : G → ℂ) (hf : NativeSmooth f) (g : G) :
    ContDiff ℝ (⊤ : ℕ∞) (expLift f g) := by
  let e : LieCoordinates F → MatrixProduct F := fun a v =>
    NormedSpace.exp (sl2Matrix (fun j => a (v,j)))
  have he : ContDiff ℝ (⊤ : ℕ∞) e := by
    exact contDiff_pi.mpr (fun v => contDiff_pi.mpr (fun i => contDiff_pi.mpr (fun j => matrixExpEntry_smooth v i j)))
  have hi (a) : e a ∈ invertibleProducts := by
    intro v
    exact Matrix.GeneralLinearGroup.det_ne_zero (matrixExponential (sl2Matrix (fun j => a (v,j))))
  have h := (matrixPullback_smooth f hf g).comp (he.contDiffOn (s := Set.univ)) (fun a _ => hi a)
  rw [contDiffOn_univ] at h
  convert h using 1
  funext a
  change expLift f g a = matrixPullback f g (e a)
  rw [matrixPullback, dif_pos (hi a)]
  unfold expLift exponential
  congr 3
  funext v
  congr 1
  apply Units.ext
  rfl

open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming word → word
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeWordAction renaming actual_eq_word → actual_eq_word
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeWordAction renaming native_word_smooth → native_word_smooth
open KPContActualSphericalRightFieldIdentification
open KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource

def sixWord (w : List (B F)) (f : G → ℂ) : G → ℂ := word F ζ hζ w f

theorem sixWord_smooth (f : G → ℂ) (hf : NativeSmooth f) (w : List (B F)) :
    NativeSmooth (sixWord w f) := by
  let e := (lieEnumeration F).trans (actualBasisReindex F)
  let v := w.map e.symm
  have h := native_word_smooth F ζ hζ f hf v
  rw [actual_eq_word] at h
  have he : v.map (fun b => actualBasisReindex F (lieEnumeration F b)) = w := by
    change (w.map e.symm).map e = w
    simp
  rw [he] at h
  exact h

def jet (a : LieCoordinates F) (f : G → ℂ) (g : G) : ℂ :=
  fderiv ℝ (expLift f g) 0 a

theorem direction_hasDerivAt (f : G → ℂ) (hf : NativeSmooth f) (g : G)
    (a : LieCoordinates F) :
    HasDerivAt (fun t : ℝ => expLift f g (t • a)) (jet a f g) 0 := by
  have hd := (hasDerivAt_id (0 : ℝ)).smul_const a
  have hs := ((expLift_smooth f hf g).differentiable (by simp) 0).hasFDerivAt
  have hs' : HasFDerivAt (expLift f g) (fderiv ℝ (expLift f g) 0) ((0 : ℝ) • a) := by simpa using hs
  convert hs'.comp_hasDerivAt 0 hd using 1 <;> simp [jet, Function.comp_def]

theorem derivative_eq_jet (f : G → ℂ) (hf : NativeSmooth f) (g : G) (b : B F) :
    KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 f g = jet (Pi.single b 1) f g := by
  have h := direction_hasDerivAt f hf g (Pi.single b 1)
  have he : (fun t : ℝ => expLift f g (t • Pi.single b 1)) =
      (fun t : ℝ => f (g * archimedeanInsertion F ζ hζ (flow F b t))) := by
    funext t
    unfold expLift flow
    congr 4
    funext c
    by_cases hc : c = b <;> simp [Pi.single_apply, hc]
  rw [he] at h
  exact h.deriv

def translate (k : GInfinity F) (f : G → ℂ) (g : G) : ℂ :=
  f (g * archimedeanInsertion F ζ hζ k)

theorem translate_smooth (k : GInfinity F) (f : G → ℂ) (hf : NativeSmooth f) :
    NativeSmooth (translate k f) := by
  intro g
  let m : ArchCoordinates F → MatrixProduct F := fun x v =>
    (!![x v 1 + x v 0 * x v 2, x v 0; x v 2, 1]) * (k v).out.val
  have hm : ContDiff ℝ (⊤ : ℕ∞) m := by
    apply contDiff_pi.mpr; intro v
    apply contDiff_pi.mpr; intro i
    apply contDiff_pi.mpr; intro j
    fin_cases i <;> fin_cases j <;> simp [m, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> fun_prop
  have hv (x) (hx : x ∈ archDomain F) (v) : m x v = (rightMatrix (x v) * (k v).out).val := by
    rw [Units.val_mul, rightMatrix_val _ (hx v)]
  have hi (x) (hx : x ∈ archDomain F) : m x ∈ invertibleProducts := by
    intro v
    rw [hv x hx v]
    exact Matrix.GeneralLinearGroup.det_ne_zero _
  have h := (matrixPullback_smooth f hf g).comp hm.contDiffOn hi
  apply h.congr
  intro x hx
  change translate k f (g * archChart F ζ hζ x) = matrixPullback f g (m x)
  rw [matrixPullback, dif_pos (hi x hx)]
  unfold translate
  rw [right_insertion, mul_assoc, ← (archimedean_insertion_properties F ζ hζ).2.1]
  congr 3
  funext v
  change Matrix.ProjGenLinGroup.mk (rightMatrix (x v)) * k v = _
  have hk : Matrix.ProjGenLinGroup.mk (k v).out = k v := Quotient.out_eq _
  rw [← hk, ← map_mul]
  congr 1
  apply Units.ext
  exact (hv x hx v).symm

theorem translate_derivative (k : GInfinity F) (f : G → ℂ) (hf : NativeSmooth f)
    (g : G) (b : B F) :
    translate k (KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 f) g =
      jet (PGLComplex.productAdjointLinearEquiv (NumberField.InfinitePlace F) k (Pi.single b 1))
        (translate k f) g := by
  let a := PGLComplex.productAdjointLinearEquiv (NumberField.InfinitePlace F) k (Pi.single b 1)
  have h := direction_hasDerivAt (translate k f) (translate_smooth k f hf) g a
  have he (t : ℝ) : exponential F (t • a) * k = k * flow F b t := by
    have hex := PGLComplex.productExponential_adjoint (NumberField.InfinitePlace F) k (t • Pi.single b 1)
    have hflow : PGLComplex.productExponential (NumberField.InfinitePlace F) (t • Pi.single b 1) = flow F b t := by
      change exponential F (t • Pi.single b 1) = exponential F (fun c => if c = b then t else 0)
      congr 1
      funext c
      by_cases hc : c = b <;> simp [hc]
    rw [hflow, map_smul] at hex
    change k * flow F b t * k⁻¹ = exponential F (t • a) at hex
    rw [← hex]
    simp [mul_assoc]
  have hc : (fun t : ℝ => expLift (translate k f) g (t • a)) =
      (fun t : ℝ => f ((g * archimedeanInsertion F ζ hζ k) *
        archimedeanInsertion F ζ hζ (flow F b t))) := by
    funext t
    unfold expLift translate
    rw [mul_assoc, mul_assoc, ← (archimedean_insertion_properties F ζ hζ).2.1,
      ← (archimedean_insertion_properties F ζ hζ).2.1, he]
  rw [hc] at h
  exact h.deriv

def scalarSpace : Submodule ℂ (G → ℂ) where
  carrier := {f | NativeSmooth (F := F) (ζ := ζ) (hζ := hζ) f}
  zero_mem' := by intro g; exact contDiffOn_const
  add_mem' := by intro f h hf hh g; exact (hf g).add (hh g)
  smul_mem' := by
    intro c f hf g
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun x => c * f (g * archChart F ζ hζ x)) (archDomain F)
    exact contDiffOn_const.mul (hf g)

open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.NativeStageJets renaming rightWord_hasDerivAt_of_chart_smooth → rightWord_hasDerivAt_of_chart_smooth

def derivative (b : B F) : scalarSpace (F := F) (ζ := ζ) (hζ := hζ) →ₗ[ℂ] scalarSpace (F := F) (ζ := ζ) (hζ := hζ) where
  toFun f := ⟨KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 f.val,
    sixWord_smooth f.val f.property [b]⟩
  map_add' f h := by
    apply Subtype.ext
    funext g
    exact ((rightWord_hasDerivAt_of_chart_smooth F ζ hζ f.val f.property [] b g).add
      (rightWord_hasDerivAt_of_chart_smooth F ζ hζ h.val h.property [] b g)).deriv
  map_smul' c f := by
    apply Subtype.ext
    funext g
    exact ((rightWord_hasDerivAt_of_chart_smooth F ζ hζ f.val f.property [] b g).const_smul c).deriv

def translation (k : GInfinity F) : scalarSpace (F := F) (ζ := ζ) (hζ := hζ) →ₗ[ℂ] scalarSpace (F := F) (ζ := ζ) (hζ := hζ) where
  toFun f := ⟨translate k f.val, translate_smooth k f.val f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem jet_eq_sum (a : LieCoordinates F) (f : G → ℂ) (hf : NativeSmooth f) (g : G) :
    jet a f g = ∑ b : B F, (a b : ℂ) * KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 f g := by
  have ha : a = ∑ b : B F, a b • Pi.single b 1 := by
    funext c
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  unfold jet
  conv_lhs => arg 2; rw [ha]
  simp only [map_sum, map_smul, Complex.real_smul, derivative_eq_jet f hf]
  rfl

theorem translation_derivative (k : GInfinity F) (b : B F)
    (f : scalarSpace (F := F) (ζ := ζ) (hζ := hζ)) :
    translation k (derivative b f) = ∑ a : B F,
      ((PGLComplex.productAdjointLinearEquiv (NumberField.InfinitePlace F) k (Pi.single b 1) a : ℝ) : ℂ) •
        derivative a (translation k f) := by
  apply Subtype.ext
  funext g
  change translate k (KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 f.val) g = _
  rw [translate_derivative k f.val f.property, jet_eq_sum _ _ (translate_smooth k f.val f.property)]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

def words : ℕ → Finset (List (B F))
  | 0 => {[]}
  | n+1 => Finset.univ.biUnion (fun b : B F => (words n).image (List.cons b))

def wordVector (w : List (B F)) (f : scalarSpace (F := F) (ζ := ζ) (hζ := hζ)) : scalarSpace (F := F) (ζ := ζ) (hζ := hζ) :=
  w.foldr (fun b h => derivative b h) f

def wordSpace (n : ℕ) (f : scalarSpace (F := F) (ζ := ζ) (hζ := hζ)) :
    Submodule ℂ (scalarSpace (F := F) (ζ := ζ) (hζ := hζ)) :=
  Submodule.span ℂ ((fun w => wordVector w f) '' (words (F := F) n : Set (List (B F))))

theorem derivative_mem_wordSpace (n : ℕ) (f : scalarSpace (F := F) (ζ := ζ) (hζ := hζ))
    (b : B F) {v : scalarSpace (F := F) (ζ := ζ) (hζ := hζ)} (hv : v ∈ wordSpace n f) :
    derivative b v ∈ wordSpace (n+1) f := by
  unfold wordSpace at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    apply Submodule.subset_span
    refine ⟨b :: w, ?_, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩
  | zero => simpa using (wordSpace (n+1) f).zero_mem
  | add x y hx hy ix iy => simpa using (wordSpace (n+1) f).add_mem ix iy
  | smul c x hx ix => simpa using (wordSpace (n+1) f).smul_mem c ix

theorem translate_word_mem (f : scalarSpace (F := F) (ζ := ζ) (hζ := hζ))
    (k : GInfinity F) (hk : translation k f = f) (w : List (B F)) :
    translation k (wordVector w f) ∈ wordSpace w.length f := by
  induction w with
  | nil =>
    change translation k f ∈ _
    rw [hk]
    exact Submodule.subset_span ⟨[], by simp [words], rfl⟩
  | cons b w ih =>
    change translation k (derivative b (wordVector w f)) ∈ wordSpace (w.length+1) f
    rw [translation_derivative]
    apply Submodule.sum_mem
    intro a ha
    apply Submodule.smul_mem
    exact derivative_mem_wordSpace _ f a ih

theorem wordVector_val (w : List (B F)) (f : scalarSpace (F := F) (ζ := ζ) (hζ := hζ)) :
    (wordVector w f).val = sixWord w f.val := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 (wordVector w f).val = _
    rw [ih]
    rfl

theorem sixWord_kFinite (f : G → ℂ) (hf : NativeSmooth f)
    (hk : ∀ (k : KPMsGreenFlux.K F) g,
      f (g * KPMsGreenFlux.compactInsertion F ζ hζ k) = f g)
    (w : List (B F)) : KPMsGreenFlux.KFinite F ζ hζ (sixWord w f) := by
  let v : scalarSpace (F := F) (ζ := ζ) (hζ := hζ) := ⟨f, hf⟩
  let W := wordSpace w.length v
  let W' := W.map (scalarSpace (F := F) (ζ := ζ) (hζ := hζ)).subtype
  have hfg : W.FG := Submodule.fg_span ((words (F := F) w.length).finite_toSet.image _)
  letI : Module.Finite ℂ W' := Module.Finite.of_fg (hfg.map _)
  let S := Submodule.span ℂ (Set.range (fun k : KPMsGreenFlux.K F =>
    fun g => sixWord w f (g * KPMsGreenFlux.compactInsertion F ζ hζ k)))
  have hle : S ≤ W' := by
    apply Submodule.span_le.mpr
    rintro u ⟨k, rfl⟩
    have hkv : translation (fun a => (k a).val) v = v := by
      apply Subtype.ext
      funext g
      exact hk k g
    refine Submodule.mem_map.mpr ⟨translation (fun a => (k a).val) (wordVector w v),
      translate_word_mem v _ hkv w, ?_⟩
    funext g
    change (wordVector w v).val (g * KPMsGreenFlux.compactInsertion F ζ hζ k) = _
    rw [wordVector_val]
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

theorem actualRightWord_kFinite (f : G → ℂ) (hf : NativeSmooth f)
    (hk : ∀ (k : KPMsGreenFlux.K F) g,
      f (g * KPMsGreenFlux.compactInsertion F ζ hζ k) = f g)
    (w : List (Fin (groupDimension F))) :
    KPMsGreenFlux.KFinite F ζ hζ (actualRightWord F ζ hζ w f) := by
  rw [actual_eq_word]
  exact sixWord_kFinite f hf hk _

end DedekindZetaZeroFree.RawWordKFinite

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.ResidueCenter.AllDerivativeEigenrelations
section











noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open ResidualSphericalGeometry ResidualWeakEnergy
open KPGlobalResidualConstruction KPLiteralChamber
open KPMsClearedTruncationL2.NativeWordBridge
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
 abbrev eigencenterWordDerivative := KPSmoothActualFlowData.wordDerivative F ζ hζ

theorem represented_native_eigencenter_all_derivatives
    (Z : Smooth) (z : KPContActualAllCuspSource.Sector F ζ hζ C R P H U)
    (hz : KPContActualSmoothLineGluing.Represents F ζ hζ level R P H Z.val z)
    (eig : ℂ) (he : ∀ g, KPMsGreenFlux.casimir F ζ hζ
      (KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ C R P H U Z) g =
      eig * KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ C R P H U Z g) :
    ∀ w, MemLp (eigencenterWordDerivative F ζ hζ w (originalScalar F ζ hζ level R P H Z)) 2 R.quotientHaar := by
  let f : KPMsClearedTruncationL2.smoothSpace F ζ hζ
      (ActualSectionLift.nativeLevel F ζ hζ level) :=
    ⟨originalScalar F ζ hζ level R P H Z,
      originalScalar_mem_smoothSpace F ζ hζ level R P H Z⟩
  let up := fun g => f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)
  have hs : RawWordKFinite.NativeSmooth up := by
    intro a
    have hh := ActualSectionLift.lift_arch_smooth F ζ hζ level R P H Z a
    convert hh using 1
    funext x
    exact originalScalar_lift F ζ hζ level R P H Z _
  have hcompact (k : KPMsGreenFlux.K F) (g) :
      up (g * KPMsGreenFlux.compactInsertion F ζ hζ k) = up g :=
    originalScalar_compact F ζ hζ level R P H Z g k
  have hn : ∀ g, KPMsGreenFlux.casimir F ζ hζ up g = eig * up g := he
  let A := H.atlas level
  let Y := Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * A.threshold)
  have hd : (2 * (KPCuspLogShape.dimension F : ℝ)) ≠ 0 := by
    have hp : (0 : ℝ) < KPCuspLogShape.dimension F := by
      exact_mod_cast KPCuspLogShape.dimension_pos F H.totallyComplex
    positivity
  have hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y := by
    refine ⟨Real.exp_pos _, ?_⟩
    change A.threshold ≤ Real.log (Real.exp _) / (2 * (KPCuspLogShape.dimension F : ℝ))
    rw [Real.log_exp, mul_div_cancel_left₀ _ hd]
  apply eigen_all_word_memLp A R P (H.disintegration level) Y hY f eig
    (original_word_eigen f.val hs eig hn)
    (center_memLp_original F ζ hζ C R P H U Z z hz)
  intro w
  apply original_compact_orbit_finite
  let W := w.map (wordIndexEquiv F).symm
  have hw : W.map (wordIndexEquiv F) = w := by simp [W]
  have hk := RawWordKFinite.actualRightWord_kFinite up hs hcompact W
  have hweq : KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ W up =
      fun g => eigencenterWordDerivative F ζ hζ w f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
    funext g
    rw [actualRightWord_eq_wordDerivative, hw]
  rw [hweq] at hk
  exact hk

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.SphericalEigenfunctionDerivativeEnergy
section










noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open ResidualSphericalGeometry ResidualWeakEnergy
open KPGlobalResidualConstruction KPLiteralChamber
open KPMsClearedTruncationL2.NativeWordBridge
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
 abbrev sphericalEigenfunctionWordDerivative := KPSmoothActualFlowData.wordDerivative F ζ hζ

theorem spherical_native_eigen_all_derivatives
    (Z : Smooth)
    (h2 : MemLp (originalScalar F ζ hζ level R P H Z) 2 R.quotientHaar)
    (eig : ℂ) (he : ∀ g, KPMsGreenFlux.casimir F ζ hζ
      (KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ C R P H U Z) g =
      eig * KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ C R P H U Z g) :
    ∀ w, MemLp (sphericalEigenfunctionWordDerivative F ζ hζ w (originalScalar F ζ hζ level R P H Z)) 2 R.quotientHaar := by
  let f : KPMsClearedTruncationL2.smoothSpace F ζ hζ
      (ActualSectionLift.nativeLevel F ζ hζ level) :=
    ⟨originalScalar F ζ hζ level R P H Z,
      originalScalar_mem_smoothSpace F ζ hζ level R P H Z⟩
  let up := fun g => f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)
  have hs : RawWordKFinite.NativeSmooth up := by
    intro a
    have hh := ActualSectionLift.lift_arch_smooth F ζ hζ level R P H Z a
    convert hh using 1
    funext x
    exact originalScalar_lift F ζ hζ level R P H Z _
  have hcompact (k : KPMsGreenFlux.K F) (g) :
      up (g * KPMsGreenFlux.compactInsertion F ζ hζ k) = up g :=
    originalScalar_compact F ζ hζ level R P H Z g k
  have hn : ∀ g, KPMsGreenFlux.casimir F ζ hζ up g = eig * up g := he
  let A := H.atlas level
  let Y := Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * A.threshold)
  have hd : (2 * (KPCuspLogShape.dimension F : ℝ)) ≠ 0 := by
    have hp : (0 : ℝ) < KPCuspLogShape.dimension F := by
      exact_mod_cast KPCuspLogShape.dimension_pos F H.totallyComplex
    positivity
  have hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y := by
    refine ⟨Real.exp_pos _, ?_⟩
    change A.threshold ≤ Real.log (Real.exp _) / (2 * (KPCuspLogShape.dimension F : ℝ))
    rw [Real.log_exp, mul_div_cancel_left₀ _ hd]
  apply eigen_all_word_memLp A R P (H.disintegration level) Y hY f eig
    (original_word_eigen f.val hs eig hn)
    h2
  intro w
  apply original_compact_orbit_finite
  let W := w.map (wordIndexEquiv F).symm
  have hw : W.map (wordIndexEquiv F) = w := by simp [W]
  have hk := RawWordKFinite.actualRightWord_kFinite up hs hcompact W
  have hweq : KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ W up =
      fun g => sphericalEigenfunctionWordDerivative F ζ hζ w f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
    funext g
    rw [actualRightWord_eq_wordDerivative, hw]
  rw [hweq] at hk
  exact hk

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CompactAveraging.SmoothDescent
section






noncomputable section
open scoped Classical NumberField Topology Matrix.Norms.Elementwise
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualAverageDescent
open KPContSectorCoveredQuotientVocabulary
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
local notation "G" => ActualCover F ζ hζ
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming productEquiv → productEquiv
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming productEquiv_apply → productEquiv_apply

def descend (f : G → ℂ)
    (hr : ∀ γ : Gamma F ζ hζ, ∀ g, f (γ.val*g) = f g)
    (hk : ∀ k : K_U F ζ hζ U, ∀ g, f (g*k.val) = f g) :
    CoveredSpherical F ζ hζ U → ℂ :=
  (Quotient.lift f (by
    intro a b hab
    obtain ⟨γ,hγ,k,hk',he⟩ := DoubleCoset.rel_iff.mp hab
    rw [he, hk ⟨k,hk'⟩, hr ⟨γ,hγ⟩])) ∘
      (KPContSectorQuotientRelationsComparison.e F ζ hζ U).symm

theorem descend_pin (f : G → ℂ)
    (hr : ∀ γ : Gamma F ζ hζ, ∀ g, f (γ.val*g) = f g)
    (hk : ∀ k : K_U F ζ hζ U, ∀ g, f (g*k.val) = f g) (g : G) :
    descend F ζ hζ U f hr hk
      (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) = f g := by
  simp only [descend, Function.comp_apply, KPContSectorQuotientRelationsComparison.piTilde,
    coveredActualMap_mk, Homeomorph.symm_apply_apply]
  rfl

theorem descend_coefficient (f : G → ℂ)
    (hr : ∀ γ : Gamma F ζ hζ, ∀ g, f (γ.val*g) = f g)
    (hk : ∀ k : K_U F ζ hζ U, ∀ g, f (g*k.val) = f g)
    (x : SymmetricSpace F) (c : FiniteCover F ζ hζ) :
    descend F ζ hζ U f hr hk (Quotient.mk (coveredRelation F ζ hζ U) (x,c)) =
      f (productEquiv F ζ hζ (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ x,c)) := by
  have hp := descend_pin F ζ hζ U f hr hk
    (productEquiv F ζ hζ (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ x,c))
  simp only [KPContSectorQuotientRelationsComparison.piTilde, Function.comp_apply,
    coveredActualMap_mk, productEquiv_apply, KPContSectorQuotientRelationsComparison.e_mk,
    KPContSectorArchSphericalFibers.archBasepoint_iwasawaSection] at hp
  simpa only [productEquiv_apply] using hp
end DedekindZetaZeroFree.FourierContinuation.ResidualAverageDescent

namespace DedekindZetaZeroFree.FourierContinuation.ResidualAverageDescent
open KPContSectorCoveredQuotientVocabulary
open KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming productEquiv → productEquiv
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming productEquiv_apply → productEquiv_apply
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming diagonalUnit → diagonalUnit
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth renaming matrixPullback_at_units → matrixPullback_at_units
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
local notation "G" => ActualCover F ζ hζ
 theorem descend_coefficient_smooth (f : G → ℂ)
    (hf : RawWordKFinite.NativeSmooth f)
    (hr : ∀ γ : Gamma F ζ hζ, ∀ g, f (γ.val*g) = f g)
    (hk : ∀ k : K_U F ζ hζ U, ∀ g, f (g*k.val) = f g)
    (c : FiniteCover F ζ hζ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : SymmetricSpace F =>
      descend F ζ hζ U f hr hk (Quotient.mk (coveredRelation F ζ hζ U) (x,c))) := by
  let q : SymmetricSpace F → KPGlobalResidualConstruction.ArchCoordinates F := fun x w =>
    ![(x (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)).1,
      (Real.exp (x (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)).2 : ℂ), 0]
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := by
    apply contDiff_pi.mpr; intro w
    apply contDiff_pi.mpr; intro i
    fin_cases i
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x : SymmetricSpace F => (x (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)).1)
      fun_prop
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x : SymmetricSpace F => (Real.exp (x (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)).2 : ℂ))
      exact Complex.ofRealCLM.contDiff.comp ((show ContDiff ℝ (⊤ : ℕ∞) (fun x : SymmetricSpace F => (x (KPContSectorArchSphericalFibers.infinitePlaceEquiv F ζ hζ w)).2) from by fun_prop).exp)
    · exact contDiff_const
  have hqd : Set.MapsTo q Set.univ (KPGlobalResidualConstruction.archDomain F) := by
    intro x _ w
    change (Real.exp _ : ℂ) ≠ 0
    exact_mod_cast Real.exp_ne_zero _
  have hs := (hf (c : G)).comp hq.contDiffOn hqd
  apply contDiffOn_univ.mp
  apply hs.congr
  intro x _
  rw [descend_coefficient]
  have hpin : KPGlobalResidualConstruction.archChart F ζ hζ (q x) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ x) := by
    rw [KPLiteralChamber.right_insertion]
    congr 1
    funext w
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change (KPLiteralChamber.rightMatrix (q x w)).val i j =
      KPContSectorArchSphericalFibers.sectionMatrix F ζ hζ x w i j
    rw [KPContSectorArchSphericalFibers.sectionMatrix_formula]
    fin_cases i <;> fin_cases j <;>
      simp [KPLiteralChamber.rightMatrix, diagonalUnit, q,
        KubotaRankTwo.n, KubotaRankTwo.d, KPStandardLocalRootLifts.lowerN,
        Matrix.mul_apply, Fin.sum_univ_two, Real.exp_ne_zero]
  change f (productEquiv F ζ hζ (_,c)) = f ((c : G) * KPGlobalResidualConstruction.archChart F ζ hζ (q x))
  rw [hpin]
  have he := (productEquiv F ζ hζ).map_mul
    ((1 : KPSmoothActualFlowData.GInfinity F), c)
    (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ x, 1)
  change productEquiv F ζ hζ ((1, c) * (_, 1)) =
    productEquiv F ζ hζ (1,c) * productEquiv F ζ hζ (_,1) at he
  simp only [Prod.mk_mul_mk, one_mul, mul_one, productEquiv_apply,
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1,
    one_mul, OneMemClass.coe_one, mul_one] at he
  simpa only [productEquiv_apply, KPContSectorArchSphericalFibers.iwasawaSection] using congrArg f he
end DedekindZetaZeroFree.FourierContinuation.ResidualAverageDescent

namespace DedekindZetaZeroFree.FourierContinuation.ResidualAverageDescent
open KPContSectorCoveredQuotientVocabulary KPContSectorScalarLineAlgebra
open KPContSectorSmoothFramesSupport
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming productEquiv → productEquiv
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming productEquiv_apply → productEquiv_apply
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
local notation "G" => ActualCover F ζ hζ

def genuineDescent (f : G → ℂ)
    (hr : ∀ γ : Gamma F ζ hζ, ∀ g, f (γ.val*g) = f g)
    (hk : ∀ k : K_U F ζ hζ U, ∀ g, f (g*k.val) = f g)
    (hc : ∀ ε g, f (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε * g) =
      (chi F ζ hζ ε : ℂ) * f g) : GenuineCoveredScalars F ζ hζ U :=
  ⟨descend F ζ hζ U f hr hk, by
    intro ε v
    refine Quotient.inductionOn v ?_
    rintro ⟨x,c⟩
    rw [z_mk, descend_coefficient, descend_coefficient]
    have hp := (productEquiv F ζ hζ).map_mul
      ((1 : KPSmoothActualFlowData.GInfinity F), KPCuspGenuineMonodromy.central F ζ hζ ε)
      (KPContSectorArchSphericalFibers.iwasawaSection F ζ hζ x,c)
    change productEquiv F ζ hζ ((1,_) * (_,c)) =
      productEquiv F ζ hζ (1,_) * productEquiv F ζ hζ (_,c) at hp
    simp only [Prod.mk_mul_mk, one_mul] at hp
    rw [hp, productEquiv_apply]
    simp only [(KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1, one_mul]
    exact hc ε _⟩

def smoothDescent (f : G → ℂ)
    (hf : RawWordKFinite.NativeSmooth f)
    (hr : ∀ γ : Gamma F ζ hζ, ∀ g, f (γ.val*g) = f g)
    (hk : ∀ k : K_U F ζ hζ U, ∀ g, f (g*k.val) = f g)
    (hc : ∀ ε g, f (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε * g) =
      (chi F ζ hζ ε : ℂ) * f g) : smoothCovered F ζ hζ U :=
  ⟨genuineDescent F ζ hζ U f hr hk hc, fun c =>
    descend_coefficient_smooth F ζ hζ U f hf hr hk c⟩
end DedekindZetaZeroFree.FourierContinuation.ResidualAverageDescent

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.DifferentialWords.SmoothL2Space
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy
open KPSmoothActualFlowData
open KPMsClearedTruncationL2
open ActualWordLinearity
open _root_.DedekindZetaZeroFree.KPMsClearedTruncationL2.ActualSmoothWordAction renaming word_append → word_append
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
 theorem word_zero (w : List (B F)) :
    wordDerivative F ζ hζ w (0 : KPSmoothActualFlowData.X F ζ hζ → ℂ) = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    funext x
    simp only [wordDerivative, ih, flowDerivative, Pi.zero_apply, deriv_const]

def smoothAllWordL2 (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) :
    Submodule ℂ (KPSmoothActualFlowData.X F ζ hζ → ℂ) where
  carrier := {f | ∀ w, SmoothAutomorphic F ζ hζ (wordDerivative F ζ hζ w f) ∧
    MemLp (wordDerivative F ζ hζ w f) 2 R.quotientHaar}
  zero_mem' := by
    intro w
    rw [word_zero]
    exact ⟨⟨continuous_const, fun x => contDiff_const⟩, MemLp.zero⟩
  add_mem' := by
    intro f g hf hg w
    rw [word_add F ζ hζ f g (hf []).1 (hg []).1 w]
    exact ⟨⟨(hf w).1.1.add (hg w).1.1,
      fun x => ((hf w).1.2 x).add ((hg w).1.2 x)⟩, ((hf w).2).add (hg w).2⟩
  smul_mem' := by
    intro c f hf w
    rw [word_smul F ζ hζ c f (hf []).1 w]
    exact ⟨⟨continuous_const.smul (hf w).1.1,
      fun x => contDiff_const.smul ((hf w).1.2 x)⟩, ((hf w).2).const_smul c⟩

theorem word_mem_smoothAllWordL2
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    {U : Level F ζ hζ} (f : smoothSpace F ζ hζ U)
    (hf : ∀ w, MemLp (wordDerivative F ζ hζ w f.val) 2 R.quotientHaar)
    (w : List (B F)) : wordDerivative F ζ hζ w f.val ∈ smoothAllWordL2 R := by
  intro v
  rw [← word_append F ζ hζ v w f.val]
  exact ⟨(ActualSmoothWordAction.word_mem F ζ hζ U (v ++ w) f).1, hf (v ++ w)⟩

end DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.FiniteCenterSums.QuotientRealization
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open ResidualSphericalGeometry ResidualWeakEnergy KPGlobalResidualConstruction
open KPMsClearedTruncationL2.NativeWordBridge
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable {n : ℕ} (U : Fin n → KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (m : Fin n → ℕ)
variable (w : ∀ i, Fin (m i) → List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
variable (a : ∀ i, Fin (m i) → ℂ)
variable (Z : ∀ i, Fin (m i) → KPContActualAllCuspSource.SmoothSections F ζ hζ M R P H (U i))
 abbrev centerSumWordDerivative := KPSmoothActualFlowData.wordDerivative F ζ hζ

def finiteCenterSum : KPSmoothActualFlowData.X F ζ hζ → ℂ :=
  ∑ i, ∑ j, a i j • centerSumWordDerivative F ζ hζ ((w i j).map (wordIndexEquiv F))
    (originalScalar F ζ hζ (KPContActualAllCuspSource.level F ζ hζ M R P H (U i)) R P H (Z i j))

theorem finiteCenterSum_mem
    (z : ∀ i, Fin (m i) → KPContActualAllCuspSource.Sector F ζ hζ M R P H (U i))
    (hz : ∀ i j, KPContActualSmoothLineGluing.Represents F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ M R P H (U i)) R P H (Z i j).val (z i j))
    (eig : ℂ)
    (he : ∀ i j g, KPMsGreenFlux.casimir F ζ hζ
      (KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ M R P H (U i) (Z i j)) g =
      eig * KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ M R P H (U i) (Z i j) g) :
    finiteCenterSum F ζ hζ M R P H U m w a Z ∈ smoothAllWordL2 R := by
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  let f : KPMsClearedTruncationL2.smoothSpace F ζ hζ
      (ActualSectionLift.nativeLevel F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ M R P H (U i))) :=
    ⟨originalScalar F ζ hζ _ R P H (Z i j), originalScalar_mem_smoothSpace F ζ hζ _ R P H (Z i j)⟩
  exact word_mem_smoothAllWordL2 R f
    (represented_native_eigencenter_all_derivatives F ζ hζ M R P H (U i)
      (Z i j) (z i j) (hz i j) eig (he i j)) _

theorem finiteCenterSum_lift (g : KPSmoothActualFlowData.G F ζ hζ) :
    finiteCenterSum F ζ hζ M R P H U m w a Z
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) =
    ∑ i, ∑ j, a i j * KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ
      (w i j) (KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ M R P H (U i) (Z i j)) g := by
  simp only [finiteCenterSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  let f := originalScalar F ζ hζ (KPContActualAllCuspSource.level F ζ hζ M R P H (U i)) R P H (Z i j)
  have hl : (fun g => f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) =
      KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ M R P H (U i) (Z i j) :=
    funext (originalScalar_lift F ζ hζ _ R P H (Z i j))
  rw [← hl, actualRightWord_eq_wordDerivative]

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Residual.IteratedRightDerivatives
section






noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField Topology
open MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.ResidualIntrinsicJets
open KPMsGreenFlux KPMsGreenFlux.IntrinsicAveraging KPSmoothActualFlowData
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
theorem wordIntegrand_joint_continuous
    (j : Cusps A) (f : KPSmoothActualFlowData.X F ζ hζ → ℂ) (hf : ∀ w, SmoothAutomorphic F ζ hζ (wordDerivative F ζ hζ w f))
    (word : List (B F)) :
    Continuous (fun p : KPCompactFourier.AdditiveQuotient F × Cover F ζ hζ =>
      wordIntegrand A j f word p.1 p.2) := by
  exact FiniteSlabActualMean.integrand_joint_continuous A j
    (IntrinsicAveraging.pullback (wordDerivative F ζ hζ word f)) ((hf word).1.comp continuous_quot_mk)
    (IntrinsicAveraging.pullback_rational _)

theorem wordIntegrand_integrable
    (dn : Measure (KPCompactFourier.AdditiveQuotient F)) [IsFiniteMeasure dn]
    (j : Cusps A) (f : KPSmoothActualFlowData.X F ζ hζ → ℂ) (hf : ∀ w, SmoothAutomorphic F ζ hζ (wordDerivative F ζ hζ w f))
    (word : List (B F)) (g : Cover F ζ hζ) :
    Integrable (fun q => wordIntegrand A j f word q g) dn := by
  have hc := (wordIntegrand_joint_continuous A j f hf word).comp
    (continuous_id.prodMk (continuous_const (y := g)))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem flow_word_joint_continuous
    (j : Cusps A) (f : KPSmoothActualFlowData.X F ζ hζ → ℂ) (hf : ∀ w, SmoothAutomorphic F ζ hζ (wordDerivative F ζ hζ w f))
    (word : List (B F)) (b : B F) (g : Cover F ζ hζ) :
    Continuous (fun p : ℝ × KPCompactFourier.AdditiveQuotient F =>
      wordIntegrand A j f word p.2
        (g * archimedeanInsertion F ζ hζ (flow F b p.1))) := by
  letI : IsTopologicalGroup (Cover F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  have hflow : Continuous (flow F b) := (flow_properties F b).2.2
  have hins : Continuous (archimedeanInsertion F ζ hζ) :=
    (archimedean_insertion_properties F ζ hζ).2.2.1
  have hmap : Continuous (fun p : ℝ × KPCompactFourier.AdditiveQuotient F =>
      (p.2, g * archimedeanInsertion F ζ hζ (flow F b p.1))) :=
    continuous_snd.prodMk (continuous_const.mul (hins.comp (hflow.comp continuous_fst)))
  change Continuous ((fun p : KPCompactFourier.AdditiveQuotient F × Cover F ζ hζ =>
    wordIntegrand A j f word p.1 p.2) ∘
      (fun p : ℝ × KPCompactFourier.AdditiveQuotient F =>
        (p.2, g * archimedeanInsertion F ζ hζ (flow F b p.1))))
  exact Continuous.comp (wordIntegrand_joint_continuous A j f hf word) hmap

theorem mean_word_flow_hasDerivAt
    (dn : Measure (KPCompactFourier.AdditiveQuotient F)) [IsFiniteMeasure dn]
    (j : Cusps A) (f : KPSmoothActualFlowData.X F ζ hζ → ℂ) (hf : ∀ w, SmoothAutomorphic F ζ hζ (wordDerivative F ζ hζ w f))
    (word : List (B F)) (b : B F) (g : Cover F ζ hζ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ q, wordIntegrand A j f word q
      (g * archimedeanInsertion F ζ hζ (flow F b s)) ∂dn)
      (∫ q, wordIntegrand A j f (b :: word) q
        (g * archimedeanInsertion F ζ hζ (flow F b t)) ∂dn) t := by
  let P : ℝ → KPCompactFourier.AdditiveQuotient F → ℂ := fun s q => wordIntegrand A j f word q
    (g * archimedeanInsertion F ζ hζ (flow F b s))
  let P' : ℝ → KPCompactFourier.AdditiveQuotient F → ℂ := fun s q => wordIntegrand A j f (b :: word) q
    (g * archimedeanInsertion F ζ hζ (flow F b s))
  have hc : Continuous (Function.uncurry P) := by
    change Continuous (fun p : ℝ × KPCompactFourier.AdditiveQuotient F =>
      wordIntegrand A j f word p.2
        (g * archimedeanInsertion F ζ hζ (flow F b p.1)))
    exact
    flow_word_joint_continuous A j f hf word b g
  have hc' : Continuous (Function.uncurry P') := by
    change Continuous (fun p : ℝ × KPCompactFourier.AdditiveQuotient F =>
      wordIntegrand A j f (b :: word) p.2
        (g * archimedeanInsertion F ζ hζ (flow F b p.1)))
    exact
    flow_word_joint_continuous A j f hf (b :: word) b g
  obtain ⟨C, hC⟩ :=
    ((isCompact_Icc : IsCompact (Set.Icc (t - 1) (t + 1))).prod (isCompact_univ : IsCompact
      (Set.univ : Set (KPCompactFourier.AdditiveQuotient F)))).exists_bound_of_continuousOn
        hc'.continuousOn
  have hi (s : ℝ) : Integrable (P s) dn := by
    change Integrable (fun q => wordIntegrand A j f word q
      (g * archimedeanInsertion F ζ hζ (flow F b s))) dn
    exact wordIntegrand_integrable A dn j f hf word _
  have hi' (s : ℝ) : Integrable (P' s) dn := by
    change Integrable (fun q => wordIntegrand A j f (b :: word) q
      (g * archimedeanInsertion F ζ hζ (flow F b s))) dn
    exact wordIntegrand_integrable A dn j f hf (b :: word) _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := dn) (F := P) (F' := P')
    (x₀ := t)
    (s := Set.Icc (t - 1) (t + 1)) (bound := fun _ => C)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s => (hi s).aestronglyMeasurable)
    (hi t)
    ((hi' t).aestronglyMeasurable)
    (Eventually.of_forall fun q s hsq => hC (s,q) ⟨hsq, Set.mem_univ q⟩)
    (integrable_const C)
    (Eventually.of_forall fun q s _ => wordIntegrand_flow_hasDerivAt A j f (hf []) word b g q s)).2

theorem rightDerivative_constantTerm_word
    (dn : Measure (KPCompactFourier.AdditiveQuotient F)) [IsFiniteMeasure dn]
    (j : Cusps A) (f : KPSmoothActualFlowData.X F ζ hζ → ℂ) (hf : ∀ w, SmoothAutomorphic F ζ hζ (wordDerivative F ζ hζ w f))
    (word : List (B F)) (w : NumberField.InfinitePlace F) (i : Fin 6) :
    rightDerivative F ζ hζ w i
      (constantTerm A dn j (IntrinsicAveraging.pullback (wordDerivative F ζ hζ word f))) =
    constantTerm A dn j
      (IntrinsicAveraging.pullback (wordDerivative F ζ hζ ((w,i) :: word) f)) := by
  funext g
  have hd := (mean_word_flow_hasDerivAt A dn j f hf word (w,i) g 0).deriv
  simpa only [rightDerivative, constantTerm, wordIntegrand,
    (flow_properties F (w,i)).1, (archimedean_insertion_properties F ζ hζ).1,
    mul_one] using hd

end DedekindZetaZeroFree.FourierContinuation.ResidualIntrinsicJets

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.Residual.OrderedDifferentialAdjoints
section







noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy
open KPMsClearedTruncationL2
open _root_.DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy renaming word_flow_hasDerivAt → word_flow_hasDerivAt
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.WeakCutoffSources renaming nativeFlow → nativeFlow
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.WeakCutoffSources renaming nativeFlow_zero → nativeFlow_zero
open _root_.DedekindZetaZeroFree.KPMsGreenFlux.ActualSharpStokes.WeakCutoffSources renaming nativeFlow_add → nativeFlow_add
private theorem continuous_slice {Y : Type*} [TopologicalSpace Y]
    (q : ℝ → Y → Y) (hq : Continuous (Function.uncurry q)) (t : ℝ) :
    Continuous (q t) := hq.comp (continuous_const.prodMk continuous_id)
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
 abbrev adjointWordDerivative := KPSmoothActualFlowData.wordDerivative F ζ hζ

theorem smooth_word_adjoint_transfer
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (f g : smoothAllWordL2 R)
    (w₁ w₂ : List (KPSmoothActualFlowData.B F)) (b : KPSmoothActualFlowData.B F)
 :
    (∫ x, star (adjointWordDerivative (b :: w₁) f.val x) * adjointWordDerivative w₂ g.val x ∂ R.quotientHaar) =
      -(∫ x, star (adjointWordDerivative w₁ f.val x) * adjointWordDerivative (b :: w₂) g.val x ∂ R.quotientHaar) := by

  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.2
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  letI : BorelSpace (X F ζ hζ) := ⟨rfl⟩
  let Γ := KPSmoothActualFlowData.rationalSubgroup F ζ hζ
  have hopen : IsOpenQuotientMap (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hΓ : IsClosed (Γ : Set (G F ζ hζ)) :=
    (ActualQuotient.actual_rational_closed_discrete F ζ hζ).1
  letI : T2Space (X F ζ hζ) :=
    (t2Space_iff_of_isOpenQuotientMap hopen).mpr (by
      convert hΓ.preimage (continuous_snd.mul continuous_fst.inv) using 1
      ext p
      exact Quotient.eq.trans (QuotientGroup.rightRel_apply (s := Γ)))
  letI : IsFiniteMeasureOnCompacts R.quotientHaar := ⟨fun K hK =>
    lt_top_iff_ne_top.mpr
      (KPGlobalResidualKernel.RawStageL2.TruncatedEstimate.CompactCore.ArchimedeanGeometry.quotientHaar_compact_ne_top R K hK)⟩
  letI : SecondCountableTopology (G F ζ hζ) := ActualQuotient.actual_cover_secondCountable F ζ hζ
  letI : ContinuousConstSMul Γ (G F ζ hζ) := ⟨fun γ => continuous_const.mul continuous_id⟩
  letI : SecondCountableTopology (X F ζ hζ) := ContinuousConstSMul.secondCountableTopology
  letI : SigmaCompactSpace (X F ζ hζ) := by
    letI : SigmaCompactSpace (G F ζ hζ) := sigmaCompactSpace_of_locallyCompact_secondCountable
    rw [← isSigmaCompact_univ_iff]
    have hh := isSigmaCompact_range (continuous_quot_mk :
      Continuous (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ))
    change IsSigmaCompact (Set.range (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ)) at hh
    rw [show Set.range (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) = Set.univ from
      Set.range_eq_univ.mpr Quotient.mk_surjective] at hh
    exact hh
  letI : SigmaFinite R.quotientHaar := SigmaFinite.of_isFiniteMeasureOnCompacts _
  let q : ℝ → X F ζ hζ → X F ζ hζ := nativeFlow (F := F) (ζ := ζ) (hζ := hζ) b.1 b.2
  have hq : Continuous (Function.uncurry q) :=
    (KPSmoothQuotientTranslationFlow.continuous_rightTranslation Γ).comp
      (((KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
        (KPSmoothActualFlowData.flow_properties F b).2.2).comp continuous_fst |>.prodMk continuous_snd)
  have qzero (x : X F ζ hζ) : q 0 x = x := nativeFlow_zero b.1 b.2 x
  have qadd (s t : ℝ) (x : X F ζ hζ) : q (s+t) x = q t (q s x) :=
    nativeFlow_add b.1 b.2 s t x
  have qleft (t : ℝ) (x : X F ζ hζ) : q (-t) (q t x) = x := by
    exact (qadd t (-t) x).symm.trans ((congrArg (fun s => q s x) (add_neg_cancel t)).trans (qzero x))
  have qright (t : ℝ) (x : X F ζ hζ) : q t (q (-t) x) = x := by
    exact (qadd (-t) t x).symm.trans ((congrArg (fun s => q s x) (neg_add_cancel t)).trans (qzero x))
  have qc (t : ℝ) : Continuous (q t) := continuous_slice q hq t
  let a : ℝ → X F ζ hζ ≃ₜ X F ζ hζ := fun t =>
    { toFun := q t
      invFun := q (-t)
      left_inv := qleft t
      right_inv := qright t
      continuous_toFun := qc t
      continuous_invFun := qc (-t) }
  exact ResidualGlobalFlowIBP.invariant_flow_l2_ibp (μ := R.quotientHaar) a hq
    (fun x => nativeFlow_zero b.1 b.2 x)
    (fun t => KPMsGreenFlux.ActualSharpStokes.quotient_flow_measurePreserving R b.1 b.2 t)
    (adjointWordDerivative w₁ f.val) (adjointWordDerivative (b :: w₁) f.val) (adjointWordDerivative w₂ g.val) (adjointWordDerivative (b :: w₂) g.val)
    (f.property w₁).1.1
    (f.property (b :: w₁)).1.1
    (g.property w₂).1.1
    (g.property (b :: w₂)).1.1
    (f.property w₁).2 (f.property (b :: w₁)).2 (g.property w₂).2 (g.property (b :: w₂)).2
    (fun t x => word_flow_hasDerivAt f.val (f.property []).1 w₁ b x t)
    (fun t x => word_flow_hasDerivAt g.val (g.property []).1 w₂ b x t)

theorem smooth_ordered_word_adjoint
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (f g : smoothAllWordL2 R) (w v : List (KPSmoothActualFlowData.B F)) :
    (∫ x, star (adjointWordDerivative w f.val x) * adjointWordDerivative v g.val x ∂ R.quotientHaar) =
      (-1 : ℂ)^w.length *
        (∫ x, star (f.val x) * adjointWordDerivative (w.reverse ++ v) g.val x ∂ R.quotientHaar) := by
  induction w generalizing v with
  | nil => simp [adjointWordDerivative, KPSmoothActualFlowData.wordDerivative]
  | cons b w ih =>
    rw [smooth_word_adjoint_transfer R f g w v b, ih]
    simp only [List.length_cons, pow_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ring

end DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.FiniteCenterSums.Smoothness
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open ResidualSphericalGeometry ResidualWeakEnergy KPGlobalResidualConstruction
open KPMsClearedTruncationL2.NativeWordBridge
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable {n : ℕ} (U : Fin n → KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (m : Fin n → ℕ)
variable (w : ∀ i, Fin (m i) → List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
variable (a : ∀ i, Fin (m i) → ℂ)
variable (Z : ∀ i, Fin (m i) → KPContActualAllCuspSource.SmoothSections F ζ hζ M R P H (U i))
 abbrev rawSmoothWordDerivative := KPSmoothActualFlowData.wordDerivative F ζ hζ

open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_smul → smooth_smul

theorem finiteCenterSum_raw_smooth : KPLiteralRaw.Smooth F ζ hζ (fun g =>
    finiteCenterSum F ζ hζ M R P H U m w a Z
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) := by
  have he : (fun g => finiteCenterSum F ζ hζ M R P H U m w a Z
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) =
      ∑ i, ∑ j, a i j • KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ
        (w i j) (KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ M R P H (U i) (Z i j)) := by
    funext g
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      finiteCenterSum_lift F ζ hζ M R P H U m w a Z g
  rw [he]
  apply SharedSource.nativeSmooth_finset_sum
  intro i hi
  apply SharedSource.nativeSmooth_finset_sum
  intro j hj
  apply smooth_smul F ζ hζ
  apply SharedSource.actualRightWord_smooth
  exact SharedSource.sectionLift_smooth
    (KPContActualAllCuspSource.level F ζ hζ M R P H (U i)) R P H (Z i j)

theorem finiteCenterSum_word_raw_smooth (v : List (KPSmoothActualFlowData.B F)) :
    KPLiteralRaw.Smooth F ζ hζ (fun g => rawSmoothWordDerivative F ζ hζ v
      (finiteCenterSum F ζ hζ M R P H U m w a Z)
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) := by
  let W := v.map (wordIndexEquiv F).symm
  have hW : W.map (wordIndexEquiv F) = v := by simp [W]
  have hh := SharedSource.actualRightWord_smooth _
    (finiteCenterSum_raw_smooth F ζ hζ M R P H U m w a Z) W
  have he : KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ W
      (fun g => finiteCenterSum F ζ hζ M R P H U m w a Z
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) =
      fun g => rawSmoothWordDerivative F ζ hζ v (finiteCenterSum F ζ hζ M R P H U m w a Z)
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
    funext g
    rw [actualRightWord_eq_wordDerivative, hW]
  rwa [he] at hh

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.FiniteCenterSums.CasimirEigenvalue
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open scoped Classical NumberField BigOperators
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open ResidualSphericalGeometry ResidualWeakEnergy KPGlobalResidualConstruction
open KPMsClearedTruncationL2.NativeWordBridge
open KPContActualSphericalRightFieldIdentification
open RawWordKFinite
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeWordAction renaming actual_eq_word → actual_eq_word
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
local notation "G" => KPSmoothActualFlowData.G F ζ hζ
local notation "NS" => scalarSpace (F := F) (ζ := ζ) (hζ := hζ)

def nativeCasimir : NS →ₗ[ℂ] NS :=
  ∑ v : NumberField.InfinitePlace F, -((1 : ℂ) / 4) •
    ((derivative (v,0)).comp (derivative (v,0)) -
      (derivative (v,1)).comp (derivative (v,1)) + (2 : ℂ) •
      ((derivative (v,2)).comp (derivative (v,4)) +
       (derivative (v,4)).comp (derivative (v,2)) -
       (derivative (v,3)).comp (derivative (v,5)) -
       (derivative (v,5)).comp (derivative (v,3))))

theorem nativeCasimir_val (f : NS) : (nativeCasimir f).val =
    KPMsGreenFlux.casimir F ζ hζ f.val := by
  funext g
  simp only [nativeCasimir, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_add, Submodule.coe_sub,
    Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  rfl

variable (F ζ hζ)
variable (M : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable {n : ℕ} (U : Fin n → KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (m : Fin n → ℕ)
variable (w : ∀ i, Fin (m i) → List (Fin (groupDimension F)))
variable (a : ∀ i, Fin (m i) → ℂ)
variable (Z : ∀ i, Fin (m i) → KPContActualAllCuspSource.SmoothSections F ζ hζ M R P H (U i))

 def centerWord (i : Fin n) (j : Fin (m i)) : NS :=
  let f := originalScalar F ζ hζ (KPContActualAllCuspSource.level F ζ hζ M R P H (U i)) R P H (Z i j)
  let up := fun g => f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)
  let hs : NativeSmooth up := by
    intro g
    have hh := ActualSectionLift.lift_arch_smooth F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ M R P H (U i)) R P H (Z i j) g
    convert hh using 1
    funext x
    exact originalScalar_lift F ζ hζ _ R P H (Z i j) _
  ⟨sixWord ((w i j).map (wordIndexEquiv F)) up,
    sixWord_smooth up hs _⟩

private theorem centerWord_val (i : Fin n) (j : Fin (m i)) :
    (centerWord F ζ hζ M R P H U m w Z i j).val = fun g =>
      KPSmoothActualFlowData.wordDerivative F ζ hζ ((w i j).map (wordIndexEquiv F))
        (originalScalar F ζ hζ (KPContActualAllCuspSource.level F ζ hζ M R P H (U i)) R P H (Z i j))
          (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
  funext g
  rw [← actualRightWord_eq_wordDerivative]
  rw [actual_eq_word]
  rfl

 def finiteCenterVector : NS := ∑ i, ∑ j, a i j • centerWord F ζ hζ M R P H U m w Z i j

private theorem finiteCenterVector_val :
    (finiteCenterVector F ζ hζ M R P H U m w a Z).val = fun g =>
      finiteCenterSum F ζ hζ M R P H U m w a Z (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
  funext g
  simp only [finiteCenterVector, Submodule.coe_sum, Submodule.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, centerWord_val, finiteCenterSum]

 theorem finiteCenterSum_native_smooth : NativeSmooth (fun g =>
    finiteCenterSum F ζ hζ M R P H U m w a Z (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) := by
  rw [← finiteCenterVector_val]
  exact (finiteCenterVector F ζ hζ M R P H U m w a Z).property

theorem finiteCenterSum_native_eigen (eig : ℂ)
    (he : ∀ i j g, KPMsGreenFlux.casimir F ζ hζ
      (KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ M R P H (U i) (Z i j)) g =
      eig * KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ M R P H (U i) (Z i j) g)
    (g : G) :
    KPMsGreenFlux.casimir F ζ hζ (fun x => finiteCenterSum F ζ hζ M R P H U m w a Z
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ x)) g =
      eig * finiteCenterSum F ζ hζ M R P H U m w a Z
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
  have hc (i : Fin n) (j : Fin (m i)) :
      nativeCasimir (centerWord F ζ hζ M R P H U m w Z i j) =
        eig • centerWord F ζ hζ M R P H U m w Z i j := by
    apply Subtype.ext
    rw [nativeCasimir_val]
    funext g
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [centerWord_val]
    let f := originalScalar F ζ hζ (KPContActualAllCuspSource.level F ζ hζ M R P H (U i)) R P H (Z i j)
    have hs : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (b * archChart F ζ hζ x))) (archDomain F) := by
      intro b
      have hh := ActualSectionLift.lift_arch_smooth F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ M R P H (U i)) R P H (Z i j) b
      convert hh using 1
      funext x
      exact originalScalar_lift F ζ hζ _ R P H (Z i j) _
    have hfe : ∀ g, KPMsGreenFlux.casimir F ζ hζ
        (fun x => f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ x)) g =
        eig * f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := he i j
    exact original_word_eigen f hs eig hfe _ g
  have hsum : nativeCasimir (finiteCenterVector F ζ hζ M R P H U m w a Z) =
      eig • finiteCenterVector F ζ hζ M R P H U m w a Z := by
    simp only [finiteCenterVector, map_sum, map_smul, hc, Finset.smul_sum]
    congr 1
    funext i
    congr 1
    funext j
    exact smul_comm _ _ _
  have h := congrArg (fun x : NS => x.val g) hsum
  simpa only [nativeCasimir_val, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, finiteCenterVector_val] using h

theorem finiteCenterSum_word_eigen (eig : ℂ)
    (he : ∀ i j g, KPMsGreenFlux.casimir F ζ hζ
      (KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ M R P H (U i) (Z i j)) g =
      eig * KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ M R P H (U i) (Z i j) g)
    (q : List (KPSmoothActualFlowData.B F)) (g : G) :
    KPMsGreenFlux.casimir F ζ hζ (fun x => KPSmoothActualFlowData.wordDerivative F ζ hζ q
      (finiteCenterSum F ζ hζ M R P H U m w a Z) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ x)) g =
      eig * KPSmoothActualFlowData.wordDerivative F ζ hζ q (finiteCenterSum F ζ hζ M R P H U m w a Z)
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
  exact original_word_eigen _ (finiteCenterSum_native_smooth F ζ hζ M R P H U m w a Z) eig
    (finiteCenterSum_native_eigen F ζ hζ M R P H U m w a Z eig he) q g

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.NormalizedPeriodContinuity
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NormalizedPeriodContinuity
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming finite_literal_compact_numerator → finite_literal_compact_numerator
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.QuotientUpperOrbit renaming upper_fiber_eq → upper_fiber_eq
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.QuotientUpperOrbit renaming compact_additive_representatives → compact_additive_representatives
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.CompactPeriodDescent renaming extension_of_compact_period → extension_of_compact_period
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.FiniteCompactAssembly renaming extension_evaluates_native_pullback → extension_evaluates_native_pullback
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.GlobalScalarPin renaming germ_eq_of_open_agreement → germ_eq_of_open_agreement
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem clearing_disk_rational
    (K : Subgroup (G F ζ hζ))
    (E cleared : Flat F ζ hζ K → ℂ → Functions F ζ hζ)
    (hGerm : ExceptionalGerm F ζ hζ K E cleared) (f : Flat F ζ hζ K) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Metric.ball (0 : ℂ) r,
      ∀ (γ : Matrix.ProjGenLinGroup (Fin 2) F) g,
        cleared f s (rationalLift F ζ hζ γ * g) = cleared f s g := by
  obtain ⟨U, r, ho, hc, hch, hr, hb, hm, he, ha⟩ := hGerm.2 f
  refine ⟨r, hr, ?_⟩
  intro s hs γ g
  have hE := germ_eq_of_open_agreement
    (fun z => E f z (rationalLift F ζ hζ γ * g)) (fun z => E f z g)
    U {z : ℂ | (1 : ℝ) / 3 < z.re} hc.isPreconnected
    (isOpen_lt continuous_const Complex.continuous_re) (by refine ⟨1, ?_⟩; norm_num)
    hch (hm _) (hm _) (fun z hz => by
      dsimp only
      rw [hGerm.1 f z hz _, hGerm.1 f z hz _]
      exact KPLiteralExceptionalResidue.ResidueAutomorphy.eisenstein_rational F ζ hζ K f z hz γ g)
    0 (hb (Metric.mem_ball_self hr))
  have hnear : (fun z => cleared f z (rationalLift F ζ hζ γ * g)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => cleared f z g) := by
    filter_upwards [hE, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
      self_mem_nhdsWithin] with z hz hzball hz0
    rw [he z hzball hz0]
    simp only [Pi.smul_apply, smul_eq_mul, hz]
  have hnear' := ((ha _ 0 (Metric.mem_ball_self hr)).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (ha _ 0 (Metric.mem_ball_self hr)).continuousAt).mp hnear
  exact (ha _).eqOn_of_preconnected_of_eventuallyEq (ha _)
    (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr) hnear' hs

end DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NormalizedPeriodContinuity

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CompactPeriodNumerator
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion TensorActionSource
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.QuotientUpperOrbit renaming upper_fiber_eq → upper_fiber_eq
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.QuotientUpperOrbit renaming compact_additive_representatives → compact_additive_representatives
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NormalizedPeriodContinuity renaming clearing_disk_rational → clearing_disk_rational
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.CompactPeriodDescent renaming extension_of_compact_period → extension_of_compact_period
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.FiniteCompactAssembly renaming extension_evaluates_native_pullback → extension_evaluates_native_pullback
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C)
  (plusReference R.A P C) (bad R.A P C)
local notation "AF" => ownedLiteralResidueFamily (full_product_compact_iwasawa R)
set_option maxHeartbeats 2400000

theorem core_compact_period_clearing (x : V)
    (μ : Measure (KPAdditiveQuotient F)) (hμ : μ.IsAddHaarMeasure) (g : G F ζ hζ) :
    ∃ (r : ℝ) (B : ℂ → ℂ), 0 < r ∧
      Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
      AnalyticOnNhd ℂ B (Metric.ball (0 : ℂ) r) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) r,
        Integrable (fun q : KPAdditiveQuotient F => (AF).cleared
          (coreFlatInsertion R P C x) s
          (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g)) μ ∧
        B s = ∫ q : KPAdditiveQuotient F, (AF).cleared
          (coreFlatInsertion R P C x) s
          (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) ∂μ := by
  letI : CompactSpace (KPAdditiveQuotient F) := (additiveAdeleQuotient_compactHausdorff F).1
  letI : T2Space (KPAdditiveQuotient F) := (additiveAdeleQuotient_compactHausdorff F).2
  letI : μ.IsAddHaarMeasure := hμ
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨X, hX, hqX⟩ := compact_additive_representatives F
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let q : C(X, KPAdditiveQuotient F) :=
    ⟨fun y => QuotientAddGroup.mk y.val,
      QuotientAddGroup.continuous_mk.comp continuous_subtype_val⟩
  have hq : Function.Surjective q := by
    intro y
    have hy : y ∈ (QuotientAddGroup.mk : KPAdeles F → KPAdditiveQuotient F) '' X := by
      rw [hqX]; exact Set.mem_univ y
    obtain ⟨z, hz, he⟩ := hy
    exact ⟨⟨z, hz⟩, he⟩
  let j : C(X, G F ζ hζ) :=
    ⟨fun y => KPGlobalTorusFunctionData.N F ζ hζ y.val * g,
      ((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous F ζ hζ).comp
        continuous_subtype_val).mul continuous_const⟩
  let D := j '' Set.univ
  have hD : IsCompact D := isCompact_univ.image j.continuous
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let jj : C(X, D) := ⟨fun y => ⟨j y, ⟨y, Set.mem_univ y, rfl⟩⟩,
    j.continuous.subtype_mk _⟩
  obtain ⟨t, N, ht, hb, hN, hpin⟩ := core_compact_clearing R P C x D hD
  obtain ⟨u, hu, hrat⟩ := clearing_disk_rational F ζ hζ (fullProductCompact R)
    (AF).E (AF).cleared (AF).germ (asLiteralFlat (coreFlatInsertion R P C x))
  obtain ⟨L, hL⟩ := extension_of_compact_period q hq μ
  let LL : C(D, ℂ) →L[ℂ] ℂ := L.comp (ContinuousMap.compCLM ℂ ℂ jj)
  let r := min t u
  refine ⟨r, fun s => LL (N s), lt_min ht hu,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hb,
    (LL.comp_analyticOnNhd hN).mono (Metric.ball_subset_ball (min_le_left _ _)), ?_⟩
  intro s hs
  let c : KPAdditiveQuotient F → ℂ := fun z => (AF).cleared (coreFlatInsertion R P C x) s
    (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out z) * g)
  have he (y : X) : (N s).comp jj y = c (q y) := by
    rw [ContinuousMap.comp_apply, hpin s (Metric.ball_subset_ball (min_le_left _ _) hs)]
    exact (upper_fiber_eq F ζ hζ ((AF).cleared (coreFlatInsertion R P C x) s)
      (hrat s (Metric.ball_subset_ball (min_le_right _ _) hs)) g y.val).symm
  have hc : Continuous c :=
    (Topology.IsQuotientMap.of_surjective_continuous hq q.continuous).continuous_iff.mpr
      (((N s).comp jj).continuous.congr he)
  refine ⟨?_, ?_⟩
  · simpa only [IntegrableOn, Measure.restrict_univ, c] using
      hc.continuousOn.integrableOn_compact' (μ := μ) isCompact_univ MeasurableSet.univ
  · exact extension_evaluates_native_pullback q hq μ L hL ((N s).comp jj) c he

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.WeightedPeriodResidue
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion TensorActionSource
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.QuotientUpperOrbit renaming upper_fiber_eq → upper_fiber_eq
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.QuotientUpperOrbit renaming compact_additive_representatives → compact_additive_representatives
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.CompactPeriodDescent renaming extension_of_compact_period → extension_of_compact_period
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.FiniteCompactAssembly renaming extension_evaluates_native_pullback → extension_evaluates_native_pullback
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C)
  (plusReference R.A P C) (bad R.A P C)
local notation "AF" => ownedLiteralResidueFamily (full_product_compact_iwasawa R)
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem core_period_continuation (x : V)
    (μ : Measure (KPAdditiveQuotient F)) (hμ : μ.IsAddHaarMeasure) (g : G F ζ hζ) :
    ∃ (Q A B : ℂ → ℂ) (r : ℝ),
      AnalyticOnNhd ℂ Q KPContinuation.spectralDomain ∧ Q 0 = 1 ∧
      MeromorphicOn A KPContinuation.spectralDomain ∧
      (∀ s, (1 / 3 : ℝ) < s.re → A s = Q s *
        ∫ q : KPAdditiveQuotient F, eisenstein F ζ hζ (fullProductCompact R)
          (coreFlatInsertion R P C x) s
          (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) ∂μ) ∧
      0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
      AnalyticOnNhd ℂ B (Metric.ball (0 : ℂ) r) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → B s = s * A s) ∧
      B 0 = ∫ q : KPAdditiveQuotient F, coreResidue R P C x
        (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) ∂μ := by
  letI : CompactSpace (KPAdditiveQuotient F) := (additiveAdeleQuotient_compactHausdorff F).1
  letI : T2Space (KPAdditiveQuotient F) := (additiveAdeleQuotient_compactHausdorff F).2
  letI : μ.IsAddHaarMeasure := hμ
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  let f : Flat F ζ hζ (fullProductCompact R) := asLiteralFlat (coreFlatInsertion R P C x)
  obtain ⟨X, hX, hqX⟩ := compact_additive_representatives F
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let q : C(X, KPAdditiveQuotient F) :=
    ⟨fun y => QuotientAddGroup.mk y.val,
      QuotientAddGroup.continuous_mk.comp continuous_subtype_val⟩
  have hq : Function.Surjective q := by
    intro y
    have hy : y ∈ (QuotientAddGroup.mk : KPAdeles F → KPAdditiveQuotient F) '' X := by
      rw [hqX]; exact Set.mem_univ y
    obtain ⟨z, hz, he⟩ := hy
    exact ⟨⟨z, hz⟩, he⟩
  let j : C(X, G F ζ hζ) :=
    ⟨fun y => KPGlobalTorusFunctionData.N F ζ hζ y.val * g,
      ((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous F ζ hζ).comp
        continuous_subtype_val).mul continuous_const⟩
  let D := j '' Set.univ
  have hD : IsCompact D := isCompact_univ.image j.continuous
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let jj : C(X, D) := ⟨fun y => ⟨j y, ⟨y, Set.mem_univ y, rfl⟩⟩,
    j.continuous.subtype_mk _⟩
  obtain ⟨Q, J, T, r, hQ, hQ0, hJ, hch, hr, hb, hT, hclear⟩ :=
    SharedSource.literal_compact_numerator_exists D hD (fullProductCompact R)
      (full_product_compact_iwasawa R) f
  obtain ⟨L, hL⟩ := extension_of_compact_period q hq μ
  let LL : C(D, ℂ) →L[ℂ] ℂ := L.comp (ContinuousMap.compCLM ℂ ℂ jj)
  have hcenter (a : D) : T 0 a = (AF).cleared f 0 a := by
    obtain ⟨U, u, hU, hc, hUc, hu, hub, hE, hAc, han⟩ := (AF).germ.2 f
    have he : (fun z => J z a) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun z => Q z * (AF).E f z a) := by
      apply _root_.DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation.chamber_identity_germ
        (_root_.DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation.meromorphicOn_observation (ContinuousMap.evalCLM ℂ a) J _ hJ)
        (hQ.meromorphicOn.mul ((AF).normal f a).meromorphicOn)
        KPContinuation.spectralDomain_isConnected.isPreconnected
        KPContinuation.convergenceHalfPlane_subset_spectralDomain ?_ 0 ?_
      · intro z hz
        change J z a = Q z * (AF).E f z a
        rw [hch z hz, (AF).germ.1 f z hz]
      · norm_num [KPContinuation.spectralDomain]
    have he' : (fun z => T z a) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun z => Q z * (AF).cleared f z a) := by
      filter_upwards [he, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hu), self_mem_nhdsWithin]
        with z he hz hzu hz0
      rw [hclear z hz hz0, congrFun (hAc z hzu hz0) a]
      simp only [ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul, he]
      ring
    have ha : AnalyticAt ℂ (fun z => T z a) 0 := by
      simpa only [Function.comp_def, ContinuousMap.evalCLM_apply] using
        ((ContinuousMap.evalCLM ℂ a).analyticAt _).comp (hT 0 (Metric.mem_ball_self hr))
    have hc : ContinuousAt (fun z => Q z * (AF).cleared f z a) 0 :=
      (hQ 0 (by norm_num [KPContinuation.spectralDomain])).continuousAt.mul
        (han a 0 (Metric.mem_ball_self hu)).continuousAt
    simpa only [hQ0, one_mul] using
      ((ha.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hc).mp he').eq_of_nhds
  refine ⟨Q, fun s => LL (J s), fun s => LL (T s), r, hQ, hQ0,
    _root_.DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation.meromorphicOn_observation LL J _ hJ, ?_, hr, hb,
    LL.comp_analyticOnNhd hT, ?_, ?_⟩
  · intro s hs
    rw [← integral_const_mul]
    apply extension_evaluates_native_pullback q hq μ L hL ((J s).comp jj)
    intro y
    rw [ContinuousMap.comp_apply, hch s hs]
    congr 1
    exact (upper_fiber_eq F ζ hζ (eisenstein F ζ hζ (fullProductCompact R) f s)
      (KPLiteralExceptionalResidue.ResidueAutomorphy.eisenstein_rational F ζ hζ (fullProductCompact R) f s hs)
      g y.val).symm
  · intro s hs hs0
    change LL (T s) = s * LL (J s)
    rw [hclear s hs hs0, map_smul, smul_eq_mul]
  · have hres : coreResidue R P C x = (AF).cleared f 0 := by
      change (AF).residue (literalZeroProfileEquiv (full_product_compact_iwasawa R)
        (coreFlatInsertion R P C x)) = _
      exact (AF).residue_flat _
    rw [hres]
    apply extension_evaluates_native_pullback q hq μ L hL ((T 0).comp jj)
    intro y
    rw [ContinuousMap.comp_apply, hcenter]
    exact (upper_fiber_eq F ζ hζ ((AF).cleared f 0)
      (KPLiteralExceptionalResidue.ResidueAutomorphy.residue_rational F ζ hζ (fullProductCompact R)
        (AF).E (AF).cleared (AF).germ f) g y.val).symm

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Scattering.MeromorphicNumerators
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C)
  (plusReference R.A P C) (bad R.A P C)
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem coreFlatInsertion_entire (x : V) (g : G F ζ hζ) :
    AnalyticOnNhd ℂ (fun s => (coreFlatInsertion R P C x).val s g) Set.univ := by
  intro s hs
  change AnalyticAt ℂ (fun z => Complex.exp (z * (iwasawaLogHeight R g : ℂ)) *
    quotientCoreEvaluator R.A P C x g) s
  exact (analyticAt_id.mul analyticAt_const).cexp.mul analyticAt_const

theorem core_scattering_weighted_continuation (x : V) (g : G F ζ hζ) :
    let μ := KPWildKernelUpperBound.quotientHaar F
    ∃ (Q M B : ℂ → ℂ) (r : ℝ),
      AnalyticOnNhd ℂ Q KPContinuation.spectralDomain ∧ Q 0 = 1 ∧
      MeromorphicOn M KPContinuation.spectralDomain ∧
      (∀ s, (1 / 3 : ℝ) < s.re → M s = Q s * coreScattering R P C x s g) ∧
      0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
      AnalyticOnNhd ℂ B (Metric.ball (0 : ℂ) r) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → B s = s * M s) ∧
      B 0 = ∫ q : KPAdditiveQuotient F, coreResidue R P C x
        (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) ∂μ := by
  let μ := KPWildKernelUpperBound.quotientHaar F
  obtain ⟨Q, A, T, r, hQ, hQ0, hA, hch, hr, hb, hT, hclear, hcenter⟩ :=
    core_period_continuation R P C x μ inferInstance g
  let f : ℂ → ℂ := fun s => (coreFlatInsertion R P C x).val s g
  have hf : AnalyticOnNhd ℂ f KPContinuation.spectralDomain :=
    (coreFlatInsertion_entire R P C x g).mono (Set.subset_univ _)
  have hmass : μ.real Set.univ = 1 := by simp [μ, Measure.real]
  refine ⟨Q, fun s => A s - Q s * f s, fun s => T s - s * (Q s * f s), r,
    hQ, hQ0, hA.sub (hQ.mul hf).meromorphicOn, ?_, hr, hb,
    hT.sub ((analyticOnNhd_id.mul (hQ.mul hf)).mono hb), ?_, ?_⟩
  · intro s hs
    change A s - Q s * f s = Q s * coreScattering R P C x s g
    rw [hch s hs, coreChamber_constantTerm R P C x μ inferInstance s hs g, hmass]
    simp only [Complex.ofReal_one, one_mul]
    dsimp only [f]
    ring
  · intro s hs hs0
    change T s - s * (Q s * f s) = s * (A s - Q s * f s)
    rw [hclear s hs hs0]
    ring
  · simpa only [zero_mul, sub_zero] using hcenter

theorem core_scattering_continuation (x : V) (g : G F ζ hζ) :
    let μ := KPWildKernelUpperBound.quotientHaar F
    ∃ (M B : ℂ → ℂ) (r : ℝ),
      MeromorphicNFOn M KPContinuation.spectralDomain ∧
      (∀ s, (1 / 3 : ℝ) < s.re → M s = coreScattering R P C x s g) ∧
      0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
      AnalyticOnNhd ℂ B (Metric.ball (0 : ℂ) r) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → B s = s * M s) ∧
      B 0 = ∫ q : KPAdditiveQuotient F, coreResidue R P C x
        (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) ∂μ := by
  obtain ⟨Q, A, T, t, hQ, hQ0, hA, hch, ht, htb, hT, hclear, hcenter⟩ :=
    core_scattering_weighted_continuation R P C x g
  have h0 : (0 : ℂ) ∈ KPContinuation.spectralDomain := by norm_num [KPContinuation.spectralDomain]
  have hQne : ∀ᶠ z in 𝓝 (0 : ℂ), Q z ≠ 0 :=
    (hQ 0 h0).continuousAt.eventually_ne (by rw [hQ0]; exact one_ne_zero)
  obtain ⟨u, hu, hQu⟩ := Metric.mem_nhds_iff.mp hQne
  let r := min t u
  have hr : 0 < r := lt_min ht hu
  have hb : Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans htb
  let B : ℂ → ℂ := fun z => T z / Q z
  have hB : AnalyticOnNhd ℂ B (Metric.ball (0 : ℂ) r) := by
    intro z hz
    exact (hT z (Metric.ball_subset_ball (min_le_left _ _) hz)).div (hQ z (hb hz))
      (hQu (Metric.ball_subset_ball (min_le_right _ _) hz))
  let M := toMeromorphicNFOn (fun z => A z / Q z) KPContinuation.spectralDomain
  have hm : MeromorphicOn (fun z => A z / Q z) KPContinuation.spectralDomain :=
    hA.div hQ.meromorphicOn
  refine ⟨M, B, r, meromorphicNFOn_toMeromorphicNFOn _ _, ?_, hr, hb, hB, ?_, ?_⟩
  · intro z hz
    exact ResidueContinuity.normalized_division_eq_chamber
      KPContinuation.spectralDomain_isConnected.isPreconnected
      KPContinuation.convergenceHalfPlane_subset_spectralDomain
      (isOpen_lt continuous_const Complex.continuous_re) Q A
      (fun s => coreScattering R P C x s g) hQ hQ0 h0 hA
      (coreScattering_analytic R P C x g) hch hz
  · intro z hz hz0
    let H : ℂ → ℂ := fun s => B s / s
    have hH : AnalyticAt ℂ H z := (hB z hz).div analyticAt_id hz0
    have he : (fun s => A s / Q s) =ᶠ[𝓝[≠] z] H := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz),
        nhdsWithin_le_nhds (eventually_ne_nhds hz0)] with s hs hs0
      dsimp only [H, B]
      rw [hclear s (Metric.ball_subset_ball (min_le_left _ _) hs) hs0]
      field_simp
    have hMz : M z = H z := by
      dsimp only [M]
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hm (hb hz)]
      have hn := (toMeromorphicNFAt_eventuallyEq_nhds_congr he).eq_of_nhds
      rw [toMeromorphicNFAt_eq_self.mpr hH.meromorphicNFAt] at hn
      exact hn
    rw [hMz]
    dsimp only [H]
    exact (mul_div_cancel₀ (B z) hz0).symm
  · dsimp only [B]
    rw [hQ0, div_one]
    exact hcenter

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ArchimedeanCovariance
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPContFlatArchDiagonalMultiplier KPContinuation.ChamberOutgoingSource
variable {F : Type} [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
theorem raw_induced_arch_covariance (s : ℂ) (f : KPLiteralRaw.Functions F ζ hζ)
    (hf : KPLiteralRaw.Induced F ζ hζ s f)
    (u : InfinitePlace F → ℝ) (g : KPLiteralRaw.G F ζ hζ) :
    f ((aInfinity F ζ hζ u).val * g) =
      Complex.exp (((4 : ℂ)/3 + 2*s) * ((∑ w, u w : ℝ) : ℂ)) * f g := by
  let r : KPGlobalCenterRationalCharacter.R F ζ hζ :=
    ⟨aInfinity F ζ hζ u, aInfinity_mem_rational F ζ hζ u⟩
  have hc := source_character F ζ hζ 0 u
  have hc' : (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) =
      Complex.exp (((1 : ℂ)/6) * ((2 * ∑ w, u w : ℝ) : ℂ)) := by
    change (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) *
      KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ 0 (aInfinity F ζ hζ u) = _ at hc
    simpa [KPGlobalTorusBorelTwistCompatibility.normPower] using hc
  have hn : KPGlobalTorusFunctionData.N F ζ hζ (0 : KPAdeles F) = 1 :=
    map_one (KPGlobalTorusFunctionData.Nhom F ζ hζ)
  have he := hf.2 r 0 g
  simp only [hn, mul_one] at he
  change f ((aInfinity F ζ hζ u).val * g) = _ at he
  rw [he, hc']
  unfold KPGlobalExceptionalParameter.realLogPower
  change Complex.exp ((1/2+s) *
    (Real.log (((KPGlobalTorusFunctionData.delta F ζ hζ (aInfinity F ζ hζ u) : NNReal) : ℝ)) : ℂ)) *
    Complex.exp _ * f g = _
  rw [aInfinity_delta, Real.log_exp, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem raw_forward_integral_arch_covariance (s : ℂ)
    (f : KPLiteralRaw.Functions F ζ hζ) (hf : KPLiteralRaw.Induced F ζ hζ s f)
    (u : InfinitePlace F → ℝ) (g : KPLiteralRaw.G F ζ hζ) :
    (∫ y : KPAdeles F, f (ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ y *
      ((aInfinity F ζ hζ u).val * g)) ∂KPAdditiveHaar.adelicMeasure F) =
    Complex.exp (((2 : ℂ)/3 - 2*s) * ((∑ w, u w : ℝ) : ℂ)) *
      (∫ y : KPAdeles F, f (ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ y * g)
        ∂KPAdditiveHaar.adelicMeasure F) := by
  have he (y : KPAdeles F) :
      f (ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ y *
        ((aInfinity F ζ hζ u).val * g)) =
      Complex.exp (-(((4 : ℂ)/3 + 2*s) * ((∑ w, u w : ℝ) : ℂ))) *
        f (ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ
          (y * ((archDiagonalIdele F ζ hζ u)⁻¹).val) * g) := by
    rw [← mul_assoc, forward_root_arch_transport, mul_assoc]
    simpa only [Finset.sum_neg_distrib, Complex.ofReal_neg, mul_neg] using
      raw_induced_arch_covariance ζ hζ s f hf (fun w => -u w) _
  have hm : Measurable (fun y : KPAdeles F =>
      f (ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ y * g)) := by
    let := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
    have hN := KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous F ζ hζ
    exact (hf.1.1.comp ((continuous_const.mul hN).mul continuous_const)).measurable
  simp_rw [he]
  rw [integral_const_mul, integral_arch_mul F ζ hζ u _ hm, ← mul_assoc]
  congr 1
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
theorem coreScattering_arch_covariance
    (x : RestrictedTensorSimple.Core (Plus R.A P C)
      (plusReference R.A P C) (bad R.A P C))
    (s : ℂ) (u : InfinitePlace F → ℝ)
    (g : KPLiteralRaw.G F R.A.zeta12 R.A.primitive_zeta12) :
    coreScattering R P C x s
      ((aInfinity F R.A.zeta12 R.A.primitive_zeta12 u).val * g) =
    Complex.exp (((2 : ℂ)/3 - 2*s) * ((∑ w, u w : ℝ) : ℂ)) *
      coreScattering R P C x s g :=
  raw_forward_integral_arch_covariance R.A.zeta12 R.A.primitive_zeta12 s
    ((coreFlatInsertion R P C x).val s) ((coreFlatInsertion R P C x).property.1 s) u g

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Residues.UpperMeanHeightDerivative
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPContFlatArchDiagonalMultiplier

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "μ" => KPWildKernelUpperBound.quotientHaar F
theorem coreResidue_upper_arch_covariance
    (x : RestrictedTensorSimple.Core (Plus R.A P C)
      (plusReference R.A P C) (bad R.A P C))
    (u : InfinitePlace F → ℝ) (g : KPLiteralRaw.G F ζ hζ) :
    (∫ q : KPAdditiveQuotient F, coreResidue R P C x
      (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) *
        ((aInfinity F ζ hζ u).val * g)) ∂μ) =
    Complex.exp (((2 : ℂ)/3) * ((∑ w, u w : ℝ) : ℂ)) *
      (∫ q : KPAdditiveQuotient F, coreResidue R P C x
        (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) ∂μ) := by
  obtain ⟨M₁,B₁,r₁,hM₁,hch₁,hr₁,hb₁,hB₁,hclear₁,hcenter₁⟩ :=
    core_scattering_continuation R P C x ((aInfinity F ζ hζ u).val * g)
  obtain ⟨M₀,B₀,r₀,hM₀,hch₀,hr₀,hb₀,hB₀,hclear₀,hcenter₀⟩ :=
    core_scattering_continuation R P C x g
  let e : ℂ → ℂ := fun s => Complex.exp (((2 : ℂ)/3-2*s) * ((∑ w, u w : ℝ) : ℂ))
  have he : AnalyticOnNhd ℂ e Set.univ := by
    intro s hs
    dsimp [e]
    fun_prop
  have hzero : (0 : ℂ) ∈ KPContinuation.spectralDomain := by
    norm_num [KPContinuation.spectralDomain]
  have heq := KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
    hM₁.meromorphicOn ((he.mono (Set.subset_univ _)).meromorphicOn.mul hM₀.meromorphicOn)
    KPContinuation.spectralDomain_isConnected.isPreconnected
    (isOpen_lt continuous_const Complex.continuous_re)
    KPContinuation.convergenceHalfPlane_subset_spectralDomain
    (show {s : ℂ | (1/3 : ℝ) < s.re}.Nonempty from ⟨1, by norm_num⟩)
    (show Set.EqOn M₁ (fun s => e s * M₀ s) {s : ℂ | (1/3 : ℝ) < s.re} from by
      intro s hs
      change M₁ s = e s * M₀ s
      rw [hch₁ s hs,hch₀ s hs]
      exact coreScattering_arch_covariance R P C x s u g) hzero
  have hev : B₁ =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => e s * B₀ s) := by
    filter_upwards [heq, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr₁),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr₀)] with s hs hn hs₁ hs₀
    change M₁ s = e s * M₀ s at hs
    have hn' : s ≠ 0 := by simpa using hn
    rw [hclear₁ s hs₁ hn',hclear₀ s hs₀ hn',hs]
    ring
  have hlim₁ := (hB₁ 0 (Metric.mem_ball_self hr₁)).continuousAt.tendsto
  have hlim₀ := ((he 0 (Set.mem_univ _)).continuousAt.mul
    (hB₀ 0 (Metric.mem_ball_self hr₀)).continuousAt).tendsto
  have hcenter : B₁ 0 = e 0 * B₀ 0 :=
    tendsto_nhds_unique ((hlim₁.mono_left nhdsWithin_le_nhds).congr' hev)
      (hlim₀.mono_left nhdsWithin_le_nhds)
  rw [hcenter₁,hcenter₀] at hcenter
  simpa only [e,mul_zero,sub_zero] using hcenter

theorem coreResidue_upper_mean_height
    (x : RestrictedTensorSimple.Core (Plus R.A P C)
      (plusReference R.A P C) (bad R.A P C))
    (t : ℝ) (b : InfinitePlace F → ℝ) (hb : ∑ w, b w = 0)
    (g : KPLiteralRaw.G F ζ hζ) :
    (∫ q : KPAdditiveQuotient F, coreResidue R P C x
      (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) *
        ((aInfinity F ζ hζ (fun w => t+b w)).val * g)) ∂μ) =
    Complex.exp (((Module.finrank ℚ F / 2 : ℕ) : ℂ) * (2/3) * (t : ℂ)) *
      (∫ q : KPAdditiveQuotient F, coreResidue R P C x
        (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g) ∂μ) := by
  rw [coreResidue_upper_arch_covariance]
  congr 2
  rw [Finset.sum_add_distrib,hb,add_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [KPContFlatArchDiagonalMultiplier.complexDimension_eq_card F ζ hζ]
  push_cast
  ring

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Boundary.RadialHomogeneity
section






noncomputable section
open scoped Classical NumberField Topology BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPContFlatArchDiagonalMultiplier KPMsActualAngularSource
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "G" => KPGlobalTorusFunctionData.G F ζ hζ
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
local notation "Source" => KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ)

def boundaryProduct (f : Source) (x : V) (g : G) : ℂ :=
  (KPContFlatSourceRecipe.flatR F ζ hζ 0 f).val g *
    star (∫q : KPAdditiveQuotient F,
      coreResidue R P C x (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g)
      ∂KPWildKernelUpperBound.quotientHaar F)

theorem boundaryProduct_arch_covariance (f : Source) (x : V)
    (u : InfinitePlace F → ℝ) (g : G) :
    boundaryProduct R P C f x ((aInfinity F ζ hζ u).val * g) =
      Complex.exp ((2:ℂ) * ((∑w, u w : ℝ) : ℂ)) * boundaryProduct R P C f x g := by
  unfold boundaryProduct
  rw [flatR_covariance, coreResidue_upper_arch_covariance, star_mul]
  have he : star (Complex.exp (((2:ℂ)/3) * ((∑w,u w:ℝ):ℂ))) =
      Complex.exp (((2:ℂ)/3) * ((∑w,u w:ℝ):ℂ)) := by
    rw [show (((2:ℂ)/3) * ((∑w,u w:ℝ):ℂ)) = (((2:ℝ)/3 * ∑w,u w:ℝ):ℂ) by push_cast; rfl,
      ← Complex.ofReal_exp]
    change (starRingEnd ℂ) (Complex.ofReal _) = _
    exact RCLike.conj_ofReal _
  rw [he]
  simp only [mul_zero, add_zero]
  have hx : Complex.exp (((4:ℂ)/3) * ((∑w,u w:ℝ):ℂ)) *
      Complex.exp (((2:ℂ)/3) * ((∑w,u w:ℝ):ℂ)) =
      Complex.exp ((2:ℂ) * ((∑w,u w:ℝ):ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    _ = (Complex.exp (((4:ℂ)/3) * ((∑w,u w:ℝ):ℂ)) *
        Complex.exp (((2:ℂ)/3) * ((∑w,u w:ℝ):ℂ))) *
        ((KPContFlatSourceRecipe.flatR F ζ hζ 0 f).val g *
          star (∫q : KPAdditiveQuotient F,
            coreResidue R P C x (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) * g)
            ∂KPWildKernelUpperBound.quotientHaar F)) := by ring
    _ = _ := by rw [hx]

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.SourceVanishing
section






noncomputable section
open scoped Classical NumberField Topology BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPContFlatArchDiagonalMultiplier KPMsActualAngularSource
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "G" => KPGlobalTorusFunctionData.G F ζ hζ
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
local notation "Source" => KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ)

open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CanonicalStageBounds renaming literal_bounded_entire_stage → literal_bounded_entire_stage

theorem literal_source_zero_exists (K : Subgroup G)
    (hK : KPLiteralRaw.IwasawaCompact F ζ hζ K) (f : KPLiteralRaw.Flat F ζ hζ K) :
    ∃ t : Source, ∀g, (KPContFlatSourceRecipe.flatR F ζ hζ 0 t).val g = f.val 0 g := by
  obtain ⟨n,ι,p,T,J,hi,hp,hs,hT,hJ,he⟩ := literal_bounded_entire_stage F ζ hζ K hK f
  exact ⟨ι (p 0),he 0⟩

theorem core_source_zero_exists (x : V) :
    ∃ t : Source, ∀g, (KPContFlatSourceRecipe.flatR F ζ hζ 0 t).val g =
      quotientCoreEvaluator R.A P C x g := by
  obtain ⟨t,ht⟩ := literal_source_zero_exists R (ThetaExpansion.fullProductCompact R)
    (ThetaExpansion.full_product_compact_iwasawa R)
    (TensorActionSource.asLiteralFlat (coreFlatInsertion R P C x))
  refine ⟨t,?_⟩
  intro g
  exact (ht g).trans (congrFun (coreFlatInsertion_zero R P C x) g)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ArchimedeanRootDerivatives
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def firstRootLocalDerivative (R : PrincipalMellin.ActualRecipe S η)
    (w : InfinitePlace F) (e : ℤ) (f : Functions R) : Functions R :=
  (Complex.I * (4 * Real.pi : ℂ))⁻¹ •
    (upperLieDerivative R w false f +
      (if e = 1 then -Complex.I else Complex.I) • upperLieDerivative R w true f)

def firstRootDerivatives (R : PrincipalMellin.ActualRecipe S η)
    (B : FirstRootCutoffs R) (f : Functions R) : Functions R :=
  (Finset.univ : Finset (InfinitePlace F)).toList.foldr
    (fun w h => firstRootLocalDerivative R w (B.exponent w) h) f

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.ArchimedeanUpperCurves
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources KPGlobalResidualConstruction
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def direction (imaginary : Bool) : ℂ := if imaginary then Complex.I else 1

def upperCoordinates (w : InfinitePlace F) (imaginary : Bool) (t : ℝ) : ArchCoordinates F :=
  fun v => ![if v = w then (t : ℂ) * direction imaginary else 0, 1, 0]

def upperCurve (w : InfinitePlace F) (imaginary : Bool) (t : ℝ) : Group R :=
  KPRationalAdelicSplitting.pglN F R.A.zeta12 R.A.primitive_zeta12
    (KPRationalAdelicSplitting.localAdele F (Sum.inl w)
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm (t : ℂ) *
        upperLieDirection R w imaginary))

theorem upperCoordinates_zero (w : InfinitePlace F) (b : Bool) :
    upperCoordinates w b 0 = archBase F := by
  funext v i
  fin_cases i <;> simp [upperCoordinates, archBase]

theorem upperCoordinates_smooth (w : InfinitePlace F) (b : Bool) :
    ContDiff ℝ (⊤ : ℕ∞) (upperCoordinates w b) := by
  apply contDiff_pi.mpr; intro v
  apply contDiff_pi.mpr; intro i
  fin_cases i <;> simp only [upperCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  · change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => if v = w then (t : ℂ) * direction b else 0)
    split_ifs
    · exact Complex.ofRealCLM.contDiff.mul contDiff_const
    · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

theorem upperCoordinates_chart (w : InfinitePlace F) (b : Bool) (t : ℝ) :
    archChart F R.A.zeta12 R.A.primitive_zeta12 (upperCoordinates w b t) = upperCurve R w b t := by
  unfold archChart upperCurve KPRationalAdelicSplitting.pglN
    KPRationalAdelicSplitting.N
  dsimp only
  apply congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12)
  apply congrArg (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12)
  apply RestrictedProduct.ext
  intro v
  dsimp only [KPRationalAdelicSplitting.NTuple, KPRationalAdelicSplitting.NCoordinates]
  cases v
  case inr v =>
    change 1 = KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr v) 0
    simp
  case inl v =>
    change KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl v)
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex _).symm
          (upperCoordinates w b t v 0)) *
      KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl v) _ *
      KPStandardLocalRootLifts.LowerN F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl v)
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex _).symm
          (upperCoordinates w b t v 2)) =
      KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl v)
        (Pi.single w
          ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm (t : ℂ) *
            upperLieDirection R w b) v)
    by_cases hv : v = w
    · subst v
      cases b <;> simp [upperCoordinates, upperLieDirection, direction, map_mul]
    · simp [upperCoordinates, hv, upperLieDirection]

theorem upperCurve_zero (w : InfinitePlace F) (b : Bool) : upperCurve R w b 0 = 1 := by
  rw [← upperCoordinates_chart, upperCoordinates_zero,
    KPInterface.ResidueConstruction.Raw.archChart_base]

theorem upperCurve_hasDeriv (w : InfinitePlace F) (b : Bool) (f : Functions R)
    (hf : KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f) (g : Group R) :
    HasDerivAt (fun t => f (g * upperCurve R w b t)) (upperLieDerivative R w b f g) 0 := by
  have hbase : archBase F ∈ archDomain F := by intro v; simp [archBase]
  have hO : IsOpen (archDomain F) := KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F
  have hc := (hf.2.1 g).contDiffAt (hO.mem_nhds hbase)
  have ht := upperCoordinates_smooth (F := F) w b
  have hd : DifferentiableAt ℝ (fun t => f (g * upperCurve R w b t)) 0 := by
    simp_rw [← upperCoordinates_chart]
    exact ((upperCoordinates_zero w b).symm ▸ hc |>.comp 0 ht.contDiffAt).differentiableAt (by simp)
  exact hd.hasDerivAt

theorem upperCurve_add (w : InfinitePlace F) (b : Bool) (s t : ℝ) :
    upperCurve R w b (s + t) = upperCurve R w b s * upperCurve R w b t := by
  have ha : KPRationalAdelicSplitting.localAdele F (Sum.inl w)
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm ((s + t : ℝ) : ℂ) *
        upperLieDirection R w b) =
    KPRationalAdelicSplitting.localAdele F (Sum.inl w)
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm (s : ℂ) *
        upperLieDirection R w b) +
    KPRationalAdelicSplitting.localAdele F (Sum.inl w)
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (R.A.complex_place w)).symm (t : ℂ) *
        upperLieDirection R w b) := by
    simp only [Complex.ofReal_add, map_add, add_mul, KPRationalAdelicSplitting.localAdele]
    apply Prod.ext
    · exact Pi.single_add _ _ _
    · change 0 = (0 : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) + 0
      simp
  unfold upperCurve KPRationalAdelicSplitting.pglN
  rw [ha, KPRationalAdelicSplitting.N_add, map_mul]

theorem upperCurve_hasDerivAt (w : InfinitePlace F) (b : Bool) (f : Functions R)
    (hf : KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f) (g : Group R) (t : ℝ) :
    HasDerivAt (fun s => f (g * upperCurve R w b s))
      (upperLieDerivative R w b f (g * upperCurve R w b t)) t := by
  have hd : HasDerivAt (fun s : ℝ => s - t) 1 t := by simpa using (hasDerivAt_id t).sub_const t
  have hout : HasDerivAt (fun s => f ((g * upperCurve R w b t) * upperCurve R w b s))
      (upperLieDerivative R w b f (g * upperCurve R w b t)) (t - t) := by
    simpa only [sub_self] using (upperCurve_hasDeriv R w b f hf (g * upperCurve R w b t))
  have h := hout.scomp (h := fun s : ℝ => s - t) t hd
  convert h using 1
  · funext s
    simp only [Function.comp_def, mul_assoc, ← upperCurve_add]
    congr 2
    ring
  · simp

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.UpperRootLieDerivatives
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open scoped NumberField Classical Topology
open NumberField MeasureTheory Filter
open _root_.DedekindZetaZeroFree.KPLiteralChamber.JointProfile.ArchChartProduct renaming product_coordinate → product_coordinate
namespace DedekindZetaZeroFree.RootDerivatives
open MomentSources KPGlobalResidualConstruction KPLiteralChamber
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def chartProduct (p : ArchCoordinates F × ArchCoordinates F) : ArchCoordinates F := fun q =>
  ![p.1 q 0 + p.1 q 1 * p.2 q 0 / (1 + p.1 q 2 * p.2 q 0),
    p.1 q 1 * p.2 q 1 / (1 + p.1 q 2 * p.2 q 0)^2,
    p.2 q 2 + p.1 q 2 * p.2 q 1 / (1 + p.1 q 2 * p.2 q 0)]

theorem chartProduct_chart (x y : ArchCoordinates F) (hx : x ∈ archDomain F)
    (hy : y ∈ archDomain F) (hden : ∀ w, 1 + x w 2 * y w 0 ≠ 0) :
    archChart F R.A.zeta12 R.A.primitive_zeta12 (chartProduct (x,y)) =
      archChart F R.A.zeta12 R.A.primitive_zeta12 x *
        archChart F R.A.zeta12 R.A.primitive_zeta12 y := by
  rw [right_insertion, right_insertion, right_insertion,
    ← (KPSmoothActualFlowData.archimedean_insertion_properties F R.A.zeta12 R.A.primitive_zeta12).2.1]
  congr 1
  funext w
  change Matrix.ProjGenLinGroup.mk (rightMatrix (chartProduct (x,y) w)) =
    Matrix.ProjGenLinGroup.mk (rightMatrix (x w)) * Matrix.ProjGenLinGroup.mk (rightMatrix (y w))
  rw [← map_mul]
  have hc : chartProduct (x,y) w = rightCoordinates (rightMatrix (x w) * rightMatrix (y w)).val := by
    exact (product_coordinate (x w) (y w) (hx w) (hy w) (hden w)).symm
  rw [hc]
  apply rightCoordinates_reconstruct
  simpa [Units.val_mul, rightMatrix_val _ (hx w), rightMatrix_val _ (hy w),
    Matrix.mul_apply, Fin.sum_univ_two, add_comm] using hden w

def upperTransport (w : InfinitePlace F) (b : Bool) (x : ArchCoordinates F) (t : ℝ) :=
  chartProduct (x, upperCoordinates w b t)

def upperField (w : InfinitePlace F) (b : Bool) (x : ArchCoordinates F) : ArchCoordinates F :=
  fun v => if v = w then
    ![x v 1 * direction b, -2 * x v 1 * x v 2 * direction b, -(x v 2)^2 * direction b]
    else 0

theorem upperTransport_zero (w : InfinitePlace F) (b : Bool) (x : ArchCoordinates F) :
    upperTransport w b x 0 = x := by
  funext v i
  fin_cases i <;> simp [upperTransport, chartProduct, upperCoordinates]

theorem upperField_smooth (w : InfinitePlace F) (b : Bool) :
    ContDiff ℝ (⊤ : ℕ∞) (upperField w b) := by
  apply contDiff_pi.mpr; intro v
  by_cases hv : v = w
  · apply contDiff_pi.mpr; intro i
    fin_cases i <;> simp [upperField, hv]
    all_goals fun_prop
  · simpa [upperField, hv] using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞)
      (fun _ : ArchCoordinates F => (0 : Fin 3 → ℂ)))

theorem upperTransport_hasDeriv (w : InfinitePlace F) (b : Bool) (x : ArchCoordinates F) :
    HasDerivAt (upperTransport w b x) (upperField w b x) 0 := by
  apply hasDerivAt_pi.mpr; intro v
  apply hasDerivAt_pi.mpr; intro i
  have ht := Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
  have ha : HasDerivAt (fun t : ℝ => (t : ℂ) * direction b) (direction b) 0 := by
    simpa using ht.mul_const (direction b)
  have hd : HasDerivAt (fun t : ℝ => 1 + x v 2 * ((t : ℂ) * direction b))
      (x v 2 * direction b) 0 := by
    convert (hasDerivAt_const 0 (1 : ℂ)).add (ha.const_mul (x v 2)) using 1 <;> simp
  by_cases hv : v = w
  · fin_cases i
    · convert (hasDerivAt_const 0 (x v 0)).add
        ((ha.const_mul (x v 1)).div hd (by simp)) using 1
      · funext t; simp [upperTransport, chartProduct, upperCoordinates, hv]
      · simp [upperField, hv]
    · convert (hasDerivAt_const 0 (x v 1)).div (hd.pow 2) (by simp) using 1
      · funext t; simp [upperTransport, chartProduct, upperCoordinates, hv]
      · simp [upperField, hv]; ring
    · convert (hasDerivAt_const 0 (x v 2)).div hd (by simp) using 1
      · funext t; simp [upperTransport, chartProduct, upperCoordinates, hv]
      · simp [upperField, hv]; ring
  · convert hasDerivAt_const (0 : ℝ) (x v i) using 1
    · funext t; fin_cases i <;> simp [upperTransport, chartProduct, upperCoordinates, hv]
    · simp [upperField, hv]

theorem upperLieDerivative_chart (w : InfinitePlace F) (b : Bool) (f : Functions R)
    (hf : KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f) (g : Group R)
    (x : ArchCoordinates F) (hx : x ∈ archDomain F) :
    upperLieDerivative R w b f (g * archChart F R.A.zeta12 R.A.primitive_zeta12 x) =
      fderiv ℝ (fun y => f (g * archChart F R.A.zeta12 R.A.primitive_zeta12 y)) x
        (upperField w b x) := by
  have hO : IsOpen (archDomain F) := KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F
  have hd := ((hf.2.1 g).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have ht := upperTransport_hasDeriv w b x
  have hder := (upperTransport_zero w b x).symm ▸ hd.hasFDerivAt
  have hder := hder.comp_hasDerivAt 0 ht
  rw [upperTransport_zero] at hder
  have he : (fun t => f ((g * archChart F R.A.zeta12 R.A.primitive_zeta12 x) *
      upperCurve R w b t)) =ᶠ[𝓝 (0 : ℝ)] (fun t => f (g *
      archChart F R.A.zeta12 R.A.primitive_zeta12 (upperTransport w b x t))) := by
    have hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v, 1 + x v 2 * upperCoordinates w b t v 0 ≠ 0 := by
      apply eventually_all.mpr; intro v
      have hc : ContinuousAt (fun t : ℝ => 1 + x v 2 * upperCoordinates w b t v 0) 0 := by
        have hcv : Continuous (fun t : ℝ => upperCoordinates w b t v 0) :=
          (continuous_apply 0).comp ((continuous_apply v).comp
            (upperCoordinates_smooth w b).continuous)
        exact continuousAt_const.add (continuousAt_const.mul hcv.continuousAt)
      exact hc.eventually_ne (by simp [upperCoordinates])
    filter_upwards [hn] with t ht
    rw [← upperCoordinates_chart, mul_assoc, ← chartProduct_chart R x _ hx
      (by intro v; simp [upperCoordinates]) ht]
    rfl
  change deriv (fun t => f ((g * archChart F R.A.zeta12 R.A.primitive_zeta12 x) *
    upperCurve R w b t)) 0 = _
  rw [he.deriv_eq]
  exact hder.deriv

theorem upperLieDerivative_chart_smooth (w : InfinitePlace F) (b : Bool) (f : Functions R)
    (hf : KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f) (g : Group R) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => upperLieDerivative R w b f
      (g * archChart F R.A.zeta12 R.A.primitive_zeta12 x)) (archDomain F) := by
  have hO : IsOpen (archDomain F) := KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F
  exact (((hf.2.1 g).fderiv_of_isOpen hO (by simp)).clm_apply
    (upperField_smooth w b).contDiffOn).congr
      (fun x hx => upperLieDerivative_chart R w b f hf g x hx)

theorem upperLieDerivative_level (w : InfinitePlace F) (b : Bool) (f : Functions R)
    (U : KPGlobalTorusFunctionData.FiniteLevel F R.A.zeta12 R.A.primitive_zeta12)
    (hU : ∀ g u, u ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 U →
      f (g * u) = f g) (g u : Group R)
    (hu : u ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 U) :
    upperLieDerivative R w b f (g * u) = upperLieDerivative R w b f g := by
  obtain ⟨V, hVo, hb, hVD, hμ, hmaps, hprod, hthick, hcomm⟩ :=
    KPLiteralChamber.JointProfile.ArchChartProduct.actual_archChart_product
      F R.A.zeta12 R.A.primitive_zeta12
  change deriv (fun t => f ((g * u) * upperCurve R w b t)) 0 =
    deriv (fun t => f (g * upperCurve R w b t)) 0
  congr 1
  funext t
  rw [← upperCoordinates_chart, mul_assoc, (hcomm U u hu _).eq.symm,
    ← mul_assoc, hU _ u hu]

theorem upperLieDerivative_smooth (w : InfinitePlace F) (b : Bool) (f : Functions R)
    (hf : KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f) :
    KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 (upperLieDerivative R w b f) := by
  obtain ⟨U, hU⟩ := hf.2.2
  have hlevel := upperLieDerivative_level R w b f U hU
  have hchart := upperLieDerivative_chart_smooth R w b f hf
  refine ⟨?_, hchart, U, hlevel⟩
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  obtain ⟨V, hVo, hb, hVD, hμ, hmaps, hprod, hthick, hcomm⟩ :=
    KPLiteralChamber.JointProfile.ArchChartProduct.actual_archChart_product
      F R.A.zeta12 R.A.primitive_zeta12
  apply continuous_iff_continuousAt.mpr
  intro g
  let q := fun x => upperLieDerivative R w b f
    (g * archChart F R.A.zeta12 R.A.primitive_zeta12 x)
  have hbase : q (archBase F) = upperLieDerivative R w b f g := by
    simp [q, KPInterface.ResidueConstruction.Raw.archChart_base]
  apply tendsto_def.mpr
  intro O hO
  have hc : ContinuousAt q (archBase F) :=
    (hchart g).continuousOn.continuousAt
      ((KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F).mem_nhds (hVD hb))
  have hn : q ⁻¹' O ∈ 𝓝 (archBase F) := hc (by rwa [hbase])
  obtain ⟨W, hW, hWo, hbW⟩ := mem_nhds_iff.mp (inter_mem hn (hVo.mem_nhds hb))
  have hWV : W ⊆ V := fun x hx => (hW hx).2
  have hth := hthick W hWo hbW hWV U
  change ∀ᶠ z in 𝓝 (1 : Group R), ∃ x ∈ W, ∃ u ∈
    KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 U,
    z = archChart F R.A.zeta12 R.A.primitive_zeta12 x * u at hth
  have hg : ∀ᶠ z in 𝓝 g, ∃ x ∈ W, ∃ u ∈
      KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 U,
      g⁻¹ * z = archChart F R.A.zeta12 R.A.primitive_zeta12 x * u := by
    have h_at : g⁻¹ * g = (1 : Group R) := inv_mul_cancel g
    rw [← h_at] at hth
    exact (show ContinuousAt (fun z : Group R => g⁻¹ * z) g from
      continuousAt_const.mul continuousAt_id).eventually hth
  filter_upwards [hg] with z hz
  obtain ⟨x, hx, u, hu, he⟩ := hz
  have hz : z = (g * archChart F R.A.zeta12 R.A.primitive_zeta12 x) * u := by
    calc z = g * (g⁻¹ * z) := by simp
         _ = _ := by rw [he]; group
  change upperLieDerivative R w b f z ∈ O
  rw [hz, hlevel _ u hu]
  exact (hW hx).1

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.LieDerivatives.ChartCompactFiniteness
section








noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.RootDerivatives
open KPGlobalResidualConstruction SharedSource
open KPLiteralRaw hiding G
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def chartDerivative (X : ArchCoordinates F) (f : Functions F ζ hζ) : Functions F ζ hζ :=
  fun g => fderiv ℝ (fun x => f (g * archChart F ζ hζ x)) (archBase F) X

theorem smooth_chart_differentiable (f : Functions F ζ hζ) (hf : Smooth F ζ hζ f)
    (g : G F ζ hζ) :
    DifferentiableAt ℝ (fun x => f (g * archChart F ζ hζ x)) (archBase F) := by
  have hb : archBase F ∈ archDomain F := by intro w; simp [archBase]
  exact ((hf.2.1 g).contDiffAt
    ((KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F).mem_nhds hb)).differentiableAt
      (by simp)

def chartDerivativeLinear (X : ArchCoordinates F) :
    nativeSmoothSpace F ζ hζ →ₗ[ℂ] Functions F ζ hζ where
  toFun f := chartDerivative F ζ hζ X f.val
  map_add' f h := by
    funext g
    change fderiv ℝ ((fun x => f.val (g * archChart F ζ hζ x)) +
      (fun x => h.val (g * archChart F ζ hζ x))) (archBase F) X = _
    rw [fderiv_add (smooth_chart_differentiable F ζ hζ _ f.property g)
      (smooth_chart_differentiable F ζ hζ _ h.property g)]
    rfl
  map_smul' c f := by
    funext g
    change fderiv ℝ (fun x => c * f.val (g * archChart F ζ hζ x)) (archBase F) X = _
    rw [fderiv_const_mul (smooth_chart_differentiable F ζ hζ _ f.property g)]
    rfl

def chartDerivativeDirection (f : Functions F ζ hζ) :
    ArchCoordinates F →ₗ[ℝ] Functions F ζ hζ where
  toFun X := chartDerivative F ζ hζ X f
  map_add' X Y := by funext g; exact (fderiv ℝ _ (archBase F)).map_add X Y
  map_smul' r X := by funext g; exact (fderiv ℝ _ (archBase F)).map_smul r X

 abbrev directionBasis := Module.finBasis ℝ (ArchCoordinates F)

theorem chartDerivative_kFinite (K : Subgroup (G F ζ hζ))
    (f : Functions F ζ hζ) (hf : Smooth F ζ hζ f) (hk : KFinite F ζ hζ K f)
    (X : ArchCoordinates F) : KFinite F ζ hζ K (chartDerivative F ζ hζ X f) := by
  obtain ⟨S, hS, hfS, hstable⟩ := hk
  letI := hS
  let S' := S.comap (nativeSmoothSpace F ζ hζ).subtype
  have hfin : FiniteDimensional ℂ S' :=
    FiniteDimensional.of_injective
      ((nativeSmoothSpace F ζ hζ).subtype.restrict (fun _ hv => hv :
        ∀ v ∈ S', (nativeSmoothSpace F ζ hζ).subtype v ∈ S))
      (by intro v w h; apply Subtype.ext; apply Subtype.ext
          exact congrArg (fun z : S => z.val) h)
  letI := hfin
  let T : Submodule ℂ (Functions F ζ hζ) :=
    ⨆ i, S'.map (chartDerivativeLinear F ζ hζ (directionBasis F i))
  have hm (v : nativeSmoothSpace F ζ hζ) (hv : v ∈ S') (Y : ArchCoordinates F) :
      chartDerivative F ζ hζ Y v.val ∈ T := by
    have hs := congrArg (chartDerivativeDirection F ζ hζ v.val) ((directionBasis F).sum_repr Y)
    simp only [map_sum, map_smul] at hs
    change (chartDerivativeDirection F ζ hζ v.val) Y ∈ T
    rw [← hs]
    apply Submodule.sum_mem
    intro i hi
    change (↑((directionBasis F).repr Y i) : ℂ) •
      (chartDerivativeLinear F ζ hζ (directionBasis F i)) v ∈ T
    exact Submodule.smul_mem _ _ ((le_iSup (fun i => S'.map
      (chartDerivativeLinear F ζ hζ (directionBasis F i))) i) ⟨v,hv,rfl⟩)
  refine ⟨T, Submodule.finiteDimensional_iSup _, hm ⟨f,hf⟩ hfS X, ?_⟩
  intro k
  change T ≤ T.comap (rightAction F ζ hζ k.val)
  apply iSup_le
  intro i v hv
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨L, hL⟩ := KPActualReflectionData.AffineCompactConjugation.right_derivative_conjugation
    F ζ hζ k.val
  let u' : nativeSmoothSpace F ζ hζ := ⟨rightAction F ζ hζ k.val u.val,
    KPLiteralPeriod.NonzeroResidue.smooth_right_translate F ζ hζ u.val u.property k.val⟩
  have hu' : u' ∈ S' := hstable k u.val hu
  have he : rightAction F ζ hζ k.val (chartDerivative F ζ hζ (directionBasis F i) u.val) =
      chartDerivative F ζ hζ (L (directionBasis F i)) u'.val := by
    funext g
    exact hL u.val (smooth_chart_differentiable F ζ hζ _ u.property) _ g
  change rightAction F ζ hζ k.val (chartDerivative F ζ hζ (directionBasis F i) u.val) ∈ T
  rw [he]
  exact hm u' hu' _

variable {F ζ hζ}
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem upperLieDerivative_chartDerivative (w : NumberField.InfinitePlace F) (b : Bool)
    (f : MomentSources.Functions R) (hf : Smooth F R.A.zeta12 R.A.primitive_zeta12 f) :
    MomentSources.upperLieDerivative R w b f =
      chartDerivative F R.A.zeta12 R.A.primitive_zeta12
        (upperField w b (archBase F)) f := by
  funext g
  have hb : archBase F ∈ archDomain F := by intro v; simp [archBase]
  have h := upperLieDerivative_chart R w b f hf g (archBase F) hb
  simpa only [chartDerivative, KPInterface.ResidueConstruction.Raw.archChart_base, mul_one] using h

theorem upperLieDerivative_kFinite (K : Subgroup (MomentSources.Group R))
    (w : NumberField.InfinitePlace F) (b : Bool) (f : MomentSources.Functions R)
    (hf : Smooth F R.A.zeta12 R.A.primitive_zeta12 f)
    (hk : KFinite F R.A.zeta12 R.A.primitive_zeta12 K f) :
    KFinite F R.A.zeta12 R.A.primitive_zeta12 K (MomentSources.upperLieDerivative R w b f) := by
  rw [upperLieDerivative_chartDerivative R w b f hf]
  exact chartDerivative_kFinite F R.A.zeta12 R.A.primitive_zeta12 K f hf hk _

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.LieDerivatives.UpperRootFlows
section








noncomputable section
open scoped Classical NumberField Topology Matrix.Norms.Operator
open NumberField Filter
namespace DedekindZetaZeroFree.RootDerivatives
open KPContActualSphericalRightFieldIdentification KPGlobalResidualConstruction
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

 theorem exp_upper (z : ℂ) :
    NormedSpace.exp (!![(0 : ℂ),z;0,0]) = !![1,z;0,1] := by
  have hs : (!![(0 : ℂ),z;0,0]) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two]
  rw [NormedSpace.exp_eq_tsum ℚ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) (fun n hn => by
    have hn' : 2 ≤ n := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hn)
    rw [pow_eq_zero_of_le hn' hs,smul_zero])]
  simp [Finset.sum_range_succ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

 def upperIndex (w : InfinitePlace F) (b : Bool) : Fin (groupDimension F) :=
    (lieEnumeration F).symm (w,1,if b then 1 else 0)

 theorem upper_native_curve (w : InfinitePlace F) (b : Bool) (t : ℝ) :
    upperCurve R w b t = KPSmoothActualFlowData.archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12
      (KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single (lieEnumeration F (upperIndex w b)) 1)) := by
  rw [← upperCoordinates_chart, KPLiteralChamber.right_insertion]
  congr 1
  funext v
  unfold KPSmoothLocalQuotientCharts.matrixExp
  congr 1
  apply Units.ext
  simp only [IsUnit.unit_spec]
  have hm : KPSmoothLocalQuotientCharts.lieMatrix F
      (t • Pi.single (lieEnumeration F (upperIndex w b)) 1) v =
      !![(0 : ℂ), if v = w then (t : ℂ) * direction b else 0;0,0] := by
    ext i j
    cases b <;> fin_cases i <;> fin_cases j <;>
      simp [KPSmoothLocalQuotientCharts.lieMatrix,upperIndex,Pi.single_apply,
        direction,eq_comm, Complex.ext_iff] <;> split_ifs <;> simp_all
  rw [hm, exp_upper]
  rw [KPLiteralChamber.rightMatrix_val _ (by simp [upperCoordinates])]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperCoordinates]

 theorem upperLieDerivative_actualRight (w : InfinitePlace F) (b : Bool) (f : MomentSources.Functions R) :
    MomentSources.upperLieDerivative R w b f = actualRight F R.A.zeta12 R.A.primitive_zeta12 (upperIndex w b) f := by
  funext g
  change deriv (fun t => f (g * upperCurve R w b t)) 0 = _
  simp_rw [upper_native_curve]
  rfl

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.RationalOrbitFrequencyEquivalence
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources ThetaExpansion.SignedExpansion
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def orbitFrequency (i : OrbitIndex R) : Fˣ := Quotient.out i.1 * i.2.val

theorem orbitFrequency_class (i : OrbitIndex R) :
    (QuotientGroup.mk (orbitFrequency R i) : ThetaReflectionData.Frequency R.A) = i.1 := by
  change QuotientGroup.mk' (ThetaReflectionData.rationalGamma R.A) _ = _
  rw [orbitFrequency, map_mul]
  have h : QuotientGroup.mk' (ThetaReflectionData.rationalGamma R.A) i.2.val = 1 :=
    (QuotientGroup.eq_one_iff _).mpr i.2.property
  rw [h]
  exact (mul_one ((QuotientGroup.mk' (ThetaReflectionData.rationalGamma R.A))
    (Quotient.out i.1))).trans (Quotient.out_eq i.1)

theorem orbitFrequency_injective : Function.Injective (orbitFrequency R) := by
  intro i j h
  have hc : i.1 = j.1 := by
    rw [← orbitFrequency_class R i, ← orbitFrequency_class R j, h]
  apply Prod.ext hc
  apply Subtype.ext
  apply mul_left_cancel (a := (Quotient.out i.1 : Fˣ))
  simpa only [orbitFrequency, hc] using h

theorem orbitFrequency_surjective : Function.Surjective (orbitFrequency R) := by
  intro a
  let ξ : ThetaReflectionData.Frequency R.A := QuotientGroup.mk a
  let r : Fˣ := Quotient.out ξ
  have hr : (QuotientGroup.mk r : ThetaReflectionData.Frequency R.A) = QuotientGroup.mk a :=
    Quotient.out_eq ξ
  have hm : a / r ∈ ThetaReflectionData.rationalGamma R.A :=
    QuotientGroup.eq_iff_div_mem.mp hr.symm
  refine ⟨(ξ, ⟨a / r, hm⟩), ?_⟩
  change r * (a / r) = a
  simp [div_eq_mul_inv, mul_comm]

def orbitFrequencyEquiv : OrbitIndex R ≃ Fˣ :=
  Equiv.ofBijective (orbitFrequency R)
    ⟨orbitFrequency_injective R, orbitFrequency_surjective R⟩

theorem hasSum_orbitFrequency_iff (f : Fˣ → ℂ) (s : ℂ) :
    HasSum (fun i : OrbitIndex R => f (orbitFrequency R i)) s ↔ HasSum f s :=
  (orbitFrequencyEquiv R).hasSum_iff

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.RationalPeriodContinuity
section







noncomputable section
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def thetaFiber {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (g : Group R) (q : KPAdditiveQuotient F) : ℂ :=
  T.theta v (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
    (Quotient.out q) * g)

theorem thetaFiber_mk {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (g : Group R) (x : KPAdeles F) :
    thetaFiber R T v g (QuotientAddGroup.mk x) =
      T.theta v (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g) :=
  CompactPeriodAnalyticity.CompactPeriod.cleared_integrand_mk T v 0
    (Metric.mem_ball_self T.radius_pos) x g

theorem thetaFiber_zero {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (g : Group R) : thetaFiber R T v g 0 = T.theta v g := by
  have hn : KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F R.A.zeta12 R.A.primitive_zeta12).map_one
  simpa only [QuotientAddGroup.mk_zero, hn, one_mul] using thetaFiber_mk R T v g 0

theorem thetaFiber_continuous {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (g : Group R) : Continuous (thetaFiber R T v g) :=
  CompactPeriodAnalyticity.CompactPeriod.cleared_integrand_continuous T v 0
    (Metric.mem_ball_self T.radius_pos) g

theorem rationalCharacter_out (a : F) (q : KPAdditiveQuotient F) :
    (adelicRationalFrequencyQuotientCharacter F a q : ℂ) =
      (adelicTraceCharacter F (algebraMap F (KPAdeles F) a * Quotient.out q) : ℂ) := by
  have h := adelicRationalFrequencyQuotientCharacter_mk F a (Quotient.out q)
  simpa only [QuotientAddGroup.mk'_apply, Quotient.out_eq] using
    congrArg (fun z : Circle => (z : ℂ)) h

def rationalPeriod {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (a : F) (g : Group R) : ℂ :=
  ∫ q, thetaFiber R T v g q *
    star (adelicRationalFrequencyQuotientCharacter F a q : ℂ) ∂Q.dq

theorem orbitFrequencyValue_eq_rationalPeriod {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (v : R.A.UnitQuotient)
    (i : ThetaExpansion.SignedExpansion.OrbitIndex R) (g : Group R) :
    orbitFrequencyValue R Q T v i g = rationalPeriod R T v (orbitFrequency R i : F) g := by
  unfold orbitFrequencyValue orbitFrequencyIntegrand rationalPeriod
  simp only [rationalCharacter_out, thetaFiber, orbitFrequency]

theorem rationalPeriod_zero {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (g : Group R) :
    rationalPeriod R T v 0 g = upper R Q.dq (T.theta v) g := by
  unfold rationalPeriod upper thetaFiber
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun q => by simp [rationalCharacter_out])

theorem thetaFiber_joint_continuous {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) :
    Continuous (fun p : Group R × KPAdditiveQuotient F => thetaFiber R T v p.1 p.2) := by
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover
      F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  apply ((IsOpenQuotientMap.id (X := Group R)).prodMap
    (QuotientAddGroup.isOpenQuotientMap_mk
      (N := AdeleRing.principalSubgroup (𝓞 F) F))).continuous_comp_iff.mp
  simpa only [Function.comp_def, Prod.map, id_eq, thetaFiber_mk, Pi.mul_apply,
    Realization.theta] using
    (T.smooth v 0 (Metric.mem_ball_self T.radius_pos)).1.comp
      (((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous
        F R.A.zeta12 R.A.primitive_zeta12).comp
          (continuous_snd : Continuous (Prod.snd : Group R × KPAdeles F → KPAdeles F))).mul
        continuous_fst)

theorem rationalPeriod_continuous {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (a : F) : Continuous (rationalPeriod R T v a) := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  letI : IsFiniteMeasureOnCompacts Q.dq := ⟨fun K _ => measure_lt_top Q.dq K⟩
  have hc : Continuous (fun q : KPAdditiveQuotient F =>
      (adelicRationalFrequencyQuotientCharacter F a q : ℂ)) :=
    continuous_subtype_val.comp (continuous_adelicRationalFrequencyQuotientCharacter F a)
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k := Set.univ) isCompact_univ
  · exact ((thetaFiber_joint_continuous R T v).mul
      (hc.star.comp continuous_snd)).continuousOn
  · intro p x hp hx
    exact False.elim (hx (Set.mem_univ x))

theorem orbitFrequencyValue_continuous {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (i : ThetaExpansion.SignedExpansion.OrbitIndex R) :
    Continuous (orbitFrequencyValue R Q T v i) := by
  have he : orbitFrequencyValue R Q T v i =
      rationalPeriod R T v (orbitFrequency R i : F) :=
    funext (orbitFrequencyValue_eq_rationalPeriod R T v i)
  rw [he]
  exact rationalPeriod_continuous R T v (orbitFrequency R i : F)

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.CompactOpenAdditiveLevel
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory IsDedekindDomain
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
open _root_.DedekindZetaZeroFree.KPGlobalTorusBorelTwistCompatibility renaming finitePart_normal → finitePart_normal

theorem thetaFiber_hasSmoothAdditiveLevel_of_root_containment
    {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (g : Group R)
    (K : AddSubgroup (FiniteAdeleRing (𝓞 F) F))
    (hK : ∀ k ∈ K,
      g⁻¹ * KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (finiteLevelFiniteInclusion F k) * g ∈
          KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 Q.level) :
    HasSmoothAdditiveLevel K (thetaFiber R T v g) := by
  intro q h
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨k, hk, he⟩ := h.property
  change (QuotientAddGroup.mk (finiteLevelFiniteInclusion F k) : KPAdditiveQuotient F) = h.val at he
  rw [← he, ← QuotientAddGroup.mk_add, thetaFiber_mk, thetaFiber_mk,
    KPGlobalTorusFunctionData.N_add]
  have hmul : (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x *
      KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (finiteLevelFiniteInclusion F k)) * g =
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g) *
        (g⁻¹ * KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
          (finiteLevelFiniteInclusion F k) * g) := by group
  rw [hmul]
  exact T.common_cleared_level v 0 (Metric.mem_ball_self T.radius_pos) _ _ (hK k hk)

theorem finiteRoot_mem_finitePart (k : FiniteAdeleRing (𝓞 F) F) :
    KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
      (finiteLevelFiniteInclusion F k) ∈
        KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12 := by
  refine ⟨KPGlobalTorusFunctionData.rootTuple F R.A.zeta12 R.A.primitive_zeta12
    (finiteLevelFiniteInclusion F k), ?_, rfl⟩
  apply Subgroup.mem_iInf.mpr
  intro w
  change KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
    (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w)
      (finiteLevelFiniteInclusion F k)) = 1
  change KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) 0 = 1
  exact KPStandardLocalRootLifts.N_zero F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)

theorem thetaFiber_exists_compact_open_level
    {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (g : Group R) :
    ∃ K : AddSubgroup (FiniteAdeleRing (𝓞 F) F),
      IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)) ∧
      IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)) ∧
      HasSmoothAdditiveLevel K (thetaFiber R T v g) := by
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover
      F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  letI := finitePart_normal F R.A.zeta12 R.A.primitive_zeta12
  let n : Multiplicative (FiniteAdeleRing (𝓞 F) F) →*
      KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12 :=
    { toFun k := ⟨KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
        (finiteLevelFiniteInclusion F k.toAdd), finiteRoot_mem_finitePart R k.toAdd⟩
      map_one' := by
        apply Subtype.ext
        change KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
          (finiteLevelFiniteInclusion F 0) = 1
        rw [map_zero]
        exact (KPGlobalTorusFunctionData.Nhom F R.A.zeta12 R.A.primitive_zeta12).map_one
      map_mul' a b := by
        apply Subtype.ext
        change KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
          (finiteLevelFiniteInclusion F (a.toAdd + b.toAdd)) = _
        rw [map_add]
        exact KPGlobalTorusFunctionData.N_add F R.A.zeta12 R.A.primitive_zeta12 _ _ }
  let c := (MulAut.conjNormal (H := KPGlobalTorusFunctionData.finitePart
    F R.A.zeta12 R.A.primitive_zeta12) g⁻¹).toMonoidHom.comp n
  let K₀ : AddSubgroup (FiniteAdeleRing (𝓞 F) F) :=
    { carrier := {k | c (Multiplicative.ofAdd k) ∈ Q.level.toOpenSubgroup}
      zero_mem' := by exact (Q.level.toOpenSubgroup.toSubgroup.comap c).one_mem
      add_mem' := by
        intro a b ha hb
        exact (Q.level.toOpenSubgroup.toSubgroup.comap c).mul_mem ha hb
      neg_mem' := by
        intro a ha
        exact (Q.level.toOpenSubgroup.toSubgroup.comap c).inv_mem ha }
  let K := K₀ ⊓ KPAdelicTopology.integralAdeles F
  have hn : Continuous n := by
    apply Continuous.subtype_mk
    exact (KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous
      F R.A.zeta12 R.A.primitive_zeta12).comp
        (continuous_const.prodMk continuous_id)
  have hc : Continuous c := by
    apply Continuous.subtype_mk
    change Continuous (fun k : Multiplicative (FiniteAdeleRing (𝓞 F) F) =>
      g⁻¹ * (n k).val * (g⁻¹)⁻¹)
    exact (continuous_const.mul (continuous_subtype_val.comp hn)).mul continuous_const
  have hKo : IsOpen (K : Set (FiniteAdeleRing (𝓞 F) F)) :=
    (Q.level.toOpenSubgroup.isOpen.preimage hc).inter
      (KPAdelicTopology.integralAdeles_isOpen F)
  have hKc : IsCompact (K : Set (FiniteAdeleRing (𝓞 F) F)) :=
    (KPAdelicTopology.integralAdeles_isCompact F).of_isClosed_subset
      (K.isClosed_of_isOpen hKo) (fun _ h => h.2)
  refine ⟨K, hKc, hKo, thetaFiber_hasSmoothAdditiveLevel_of_root_containment R T v g K ?_⟩
  intro k hk
  refine ⟨c (Multiplicative.ofAdd k), hk.1, ?_⟩
  change g⁻¹ * KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
    (finiteLevelFiniteInclusion F k) * (g⁻¹)⁻¹ = _
  rw [inv_inv]

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.AbsoluteFourierReconstruction
section








noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory
open ThetaExpansion.SignedExpansion
open scoped NumberField Classical Topology
open _root_.DedekindZetaZeroFree.ThetaRationalFourierSummation renaming hasSum_of_summable_coefficients → hasSum_of_summable_coefficients
open _root_.DedekindZetaZeroFree.ThetaRationalFourierSummation renaming freq → freq
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem negativeFrequency_eq_star_rationalCharacter (a : F) (q : KPAdditiveQuotient F) :
    freq F (PrincipalOfKP.standardCharacter F) a q =
      star (adelicRationalFrequencyQuotientCharacter F a q : ℂ) := by
  change (adelicTraceQuotientCharacter F
    (QuotientAddGroup.mk (-(algebraMap F (KPAdeles F) a * Quotient.out q))) : ℂ) = _
  rw [show (QuotientAddGroup.mk (-(algebraMap F (KPAdeles F) a * Quotient.out q)) :
    KPAdditiveQuotient F) = QuotientAddGroup.mk'
      (AdeleRing.principalSubgroup (𝓞 F) F)
        (-(algebraMap F (KPAdeles F) a * Quotient.out q)) from rfl,
    adelicTraceQuotientCharacter_mk, AddChar.map_neg_eq_inv, Circle.coe_inv,
    rationalCharacter_out]
  exact Complex.inv_eq_conj (Circle.norm_coe _)

theorem rationalPeriod_hasSum_of_norm_summable {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (v : R.A.UnitQuotient) (g : Group R)
    (hs : Summable (fun a : F => ‖rationalPeriod R T v a g‖)) :
    HasSum (fun a : F => rationalPeriod R T v a g) (T.theta v g) := by
  letI : Q.dq.IsAddHaarMeasure := Q.quotientHaar
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  have he (a : F) : (∫ q, thetaFiber R T v g q *
      freq F (PrincipalOfKP.standardCharacter F) a q ∂Q.dq) =
        rationalPeriod R T v a g := by
    simp only [negativeFrequency_eq_star_rationalCharacter, rationalPeriod]
  have h := hasSum_of_summable_coefficients F (PrincipalOfKP.standardCharacter F)
    (PrincipalOfKP.standardCharacter_nontrivial F) Q.dq (thetaFiber R T v g)
    (thetaFiber_continuous R T v g) (by simpa only [he] using hs)
  simpa only [he, thetaFiber_zero] using h

theorem orbitFrequencyValue_hasSum_of_rationalPeriod_norm_summable
    {Q : AdmissibleFlatSources R} (T : Realization R Q)
    (v : R.A.UnitQuotient) (g : Group R)
    (hs : Summable (fun a : F => ‖rationalPeriod R T v a g‖)) :
    HasSum (fun i : OrbitIndex R => orbitFrequencyValue R Q T v i g)
      (T.theta v g - upper R Q.dq (T.theta v) g) := by
  have ht := hasSum_ite_sub_hasSum (rationalPeriod_hasSum_of_norm_summable R T v g hs) (0 : F)
  have hsupport : Function.support (fun a : F =>
      if a = 0 then 0 else rationalPeriod R T v a g) ⊆ {a : F | a ≠ 0} := by
    intro a ha
    by_contra h
    simp only [Set.mem_setOf_eq, not_not] at h
    subst a
    simpa using ha
  have ht' := (hasSum_subtype_iff_of_support_subset hsupport).mpr ht
  have ht'' := (unitsEquivNeZero.hasSum_iff).mpr ht'
  rw [rationalPeriod_zero] at ht''
  have hu : HasSum (fun a : Fˣ => rationalPeriod R T v (a : F) g)
      (T.theta v g - upper R Q.dq (T.theta v) g) := by
    convert ht'' using 1
    funext a
    change rationalPeriod R T v (a : F) g =
      if (a : F) = 0 then 0 else rationalPeriod R T v (a : F) g
    rw [if_neg a.ne_zero]
  have hr := (hasSum_orbitFrequency_iff R _ _).mpr hu
  simpa only [orbitFrequencyValue_eq_rationalPeriod] using hr

theorem rationalPeriod_norm_summable_at_smooth_level {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (v : R.A.UnitQuotient) (g : Group R)
    (K : AddSubgroup (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))
    (hKc : IsCompact (K : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)))
    (hKo : IsOpen (K : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)))
    (hl : HasSmoothAdditiveLevel K (thetaFiber R T v g))
    (hj : IsArchSmooth (thetaFiber R T v g)) :
    Summable (fun a : F => ‖rationalPeriod R T v a g‖) := by
  letI : Q.dq.IsAddHaarMeasure := Q.quotientHaar
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  let f := thetaFiber R T v g
  have hB (n : ℕ) (v : Fin n → mixedEmbedding.mixedSpace F) :
      BddAbove (Set.range (fun q => ‖smoothArchJet n f q v‖)) :=
    (isCompact_range (((hj.2.2 n).eval continuous_const).norm)).bddAbove
  have hunif : IsUniformArchSmoothFamily (fun z : Unit × KPAdditiveQuotient F => f z.2)
      (fun n v => sSup (Set.range (fun q => ‖smoothArchJet n f q v‖))) := by
    refine ⟨hj.1.comp continuous_snd, fun _ => hj,
      fun n => (hj.2.2 n).comp continuous_snd, ?_⟩
    intro n v p q
    exact le_csSup (hB n v) (Set.mem_range_self q)
  obtain ⟨b, hb, hp, hbound⟩ := ThetaRationalFourierSummation.rational_fourier_uniform_majorant F
    (PrincipalOfKP.standardCharacter F) (PrincipalOfKP.standardCharacter_nontrivial F)
    Q.dq K hKc hKo (fun z : Unit × KPAdditiveQuotient F => f z.2)
    (fun _ => hl) _ hunif
  apply hb.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro a
  have h := hbound () a
  change ‖∫ q, f q * freq F (PrincipalOfKP.standardCharacter F) a q ∂Q.dq‖ ≤ b a at h
  simpa only [negativeFrequency_eq_star_rationalCharacter, f, rationalPeriod] using h

theorem orbitSheet_hasSum_of_rationalPeriod_norm_summable
    {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (l : ThetaProfileHaarSheets.PositiveAxis) (z : ThetaProfileHaarSheets.Sheet R.A l)
    (hs : ∀ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
      Summable (fun a : F => ‖rationalPeriod R C.realization v a
        (signedArgument R m b z.val d)‖)) :
    HasSum (fun i : OrbitIndex R => orbitSheet R C v m b i l z)
      (weightedDigits R C.sources C.realization C.packet v m b z.val -
        weightedUpper R C.sources C.realization C.packet v m b z.val) := by
  have hh := hasSum_sum (s := Finset.univ) (fun d _ =>
    (orbitFrequencyValue_hasSum_of_rationalPeriod_norm_summable R C.realization v
      (signedArgument R m b z.val d) (hs d)).mul_left
        (digitWeight R m d))
  have hh := (hh.mul_left ((C.packet.branch v z.val)⁻¹)).mul_left
    (if QuotientGroup.mk' R.A.sixthPowers z.val ∈ R.probe.correction.B
      then (1 : ℂ) else 0)
  simpa only [orbitSheet, weightedDigits,
    weightedUpper, signedDigits, upperDigits, Finset.sum_sub_distrib, mul_sub, mul_assoc] using hh

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ArchimedeanFiberSmoothness
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory KPGlobalResidualConstruction KPLiteralChamber
open scoped NumberField Classical Topology ContDiff
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem theta_left_chart_contDiffOn {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (v : R.A.UnitQuotient) (g : Group R) :
    ContDiffOn ℝ ∞ (fun x => T.theta v
      (KPGlobalTorusBorelTwistCompatibility.groupArchChart F R.A.zeta12
        R.A.primitive_zeta12 x * g))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
  apply contDiffOn_of_locally_contDiffOn
  intro x₀ hx₀
  obtain ⟨O, q, hO, hxO, hq, hqD, he⟩ :=
    literal_group_chart_local_transition F R.A.zeta12 R.A.primitive_zeta12 g x₀ hx₀
  refine ⟨O, hO, hxO, ?_⟩
  exact (((T.smooth v 0 (Metric.mem_ball_self T.radius_pos)).2.1
    (KPGlobalTorusBorelTwistCompatibility.groupArchChart F R.A.zeta12
      R.A.primitive_zeta12 x₀ * g)).comp hq hqD).congr
      (fun x hx => congrArg (T.theta v) (he x hx)) |>.mono Set.inter_subset_right

theorem upperArch_eq_leftChart (x : mixedEmbedding.mixedSpace F) :
    KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
      (((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x, 0) : KPAdeles F) =
    KPGlobalTorusBorelTwistCompatibility.groupArchChart F R.A.zeta12
      R.A.primitive_zeta12 (fun w i =>
        if i = 0 then 0 else if i = 1 then 1 else
          (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w))
              ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x w)) := by
  unfold KPGlobalTorusFunctionData.N KPGlobalTorusBorelTwistCompatibility.groupArchChart
  congr 2
  apply RestrictedProduct.ext
  intro p
  cases p with
  | inr p =>
    change KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p) 0 = 1
    exact KPStandardLocalRootLifts.N_zero F R.A.zeta12 R.A.primitive_zeta12 _
  | inl w =>
    change KPStandardLocalRootLifts.N F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x w) = _
    simp [KPGlobalTorusBorelTwistCompatibility.groupArchTuple,
      KPStandardLocalRootLifts.LowerN_zero, KPStandardLocalRootLifts.A_one]
    congr 1
    exact ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).symm_apply_apply _).symm

theorem mixed_upper_coordinate (w : InfinitePlace F) (x : mixedEmbedding.mixedSpace F) :
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w))
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x w) =
      x.2 ⟨w, KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w⟩ := by
  have h := congrArg (fun y : mixedEmbedding.mixedSpace F =>
    y.2 ⟨w, KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w⟩)
      ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply x)
  exact h

theorem thetaFiber_arch_lift_contDiff {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (v : R.A.UnitQuotient) (g : Group R) :
    ContDiff ℝ ∞ (fun x : mixedEmbedding.mixedSpace F =>
      thetaFiber R T v g (smoothArchInclusion F x)) := by
  let c : mixedEmbedding.mixedSpace F → KPGlobalTorusBorelTwistCompatibility.GroupArch F :=
    fun x w i => if i = 0 then 0 else if i = 1 then 1 else
      x.2 ⟨w, KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w⟩
  have hc : ContDiff ℝ ∞ c := by
    apply contDiff_pi.mpr
    intro w
    apply contDiff_pi.mpr
    intro i
    dsimp only [c]
    split_ifs <;> fun_prop
  have hcd : Set.MapsTo c Set.univ (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F) := by
    intro x _ w
    simp [c]
  have hs := (theta_left_chart_contDiffOn R T v g).comp hc.contDiffOn hcd
  apply contDiffOn_univ.mp
  convert hs using 1
  funext x
  rw [smoothArchInclusion, thetaFiber_mk, upperArch_eq_leftChart]
  congr 2
  congr 1
  funext w i
  dsimp only [c]
  split_ifs <;> try rfl
  exact mixed_upper_coordinate R w x

theorem thetaFiber_isArchSmooth {Q : AdmissibleFlatSources R}
    (T : Realization R Q) (v : R.A.UnitQuotient) (g : Group R) :
    IsArchSmooth (thetaFiber R T v g) := by
  obtain ⟨K, hKc, hKo, hlev⟩ := thetaFiber_exists_compact_open_level R T v g
  apply (finiteLevel_smooth_iff K hKc hKo _ hlev).mpr
  unfold IsLevelTorusSmooth
  simpa only [smoothLevelPullback_mk K _ hlev] using thetaFiber_arch_lift_contDiff R T v g

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.OrbitSheetMajorants
section






noncomputable section
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open ThetaExpansion.SignedExpansion
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem branch_norm_one {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) (y : R.A.G) : ‖P.branch v y‖ = 1 := by
  rw [P.branch_global]
  have hp : (R.σ (((R.A.H_S (R.A.diagonal
      (R.probe.unitReps.representative v).val) y : Fˣ) : F))) ^ 6 = 1 := by
    rw [← map_pow]
    have hr := (R.A.H_S (R.A.diagonal
      (R.probe.unitReps.representative v).val) y).property
    simpa only [mem_rootsOfUnity, Units.val_pow_eq_pow_val, Units.val_one, map_one]
      using congrArg (fun u : Fˣ => R.σ (u : F)) hr
  have hn : ‖R.σ (((R.A.H_S (R.A.diagonal
      (R.probe.unitReps.representative v).val) y : Fˣ) : F))‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 6 ≠ 0)).mp
    rw [← norm_pow, hp, norm_one]
  simp only [norm_mul, Circle.norm_coe, hn, mul_one]

theorem orbitSheet_norm_le {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (i : OrbitIndex R) (l : PositiveAxis) (z : Sheet R.A l) :
    ‖orbitSheet R C v m b i l z‖ ≤
      ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
        ‖digitWeight R m d * orbitFrequencyValue R C.sources C.realization v i
          (signedArgument R m b z.val d)‖ := by
  unfold orbitSheet
  split_ifs
  · simp only [one_mul, norm_mul, norm_inv, branch_norm_one, inv_one]
    simpa only [one_mul, norm_mul] using norm_sum_le Finset.univ (fun d : ThetaDigitAverage.Dig
      (ThetaDigitAverage.rowPrimes R.A m.val m.property) =>
      digitWeight R m d * orbitFrequencyValue R C.sources C.realization v i
        (signedArgument R m b z.val d))
  · simp only [zero_mul, norm_zero]
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.SheetMultiplierMeasurability
section









set_option synthInstance.maxHeartbeats 160000

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open ThetaExpansion.SignedExpansion
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

private theorem sixthPowers_measurable (A : SArithmeticData F) :
    MeasurableSet (A.sixthPowers : Set A.G) := by
  have h : IsSigmaCompact (Set.range (fun y : A.G => y ^ 6)) :=
    isSigmaCompact_range (continuous_id.pow 6)
  obtain ⟨K, hK, hU⟩ := h
  change MeasurableSet (Set.range (fun y : A.G => y ^ 6))
  rw [← hU]
  exact MeasurableSet.iUnion (fun i => (hK i).measurableSet)

private theorem class_measurableSingleton (A : SArithmeticData F) :
    MeasurableSingletonClass A.V := by
  constructor
  intro q
  obtain ⟨y, rfl⟩ := (QuotientGroup.mk'_surjective A.sixthPowers) q
  apply measurableSet_quotient.mpr
  have he : (Quotient.mk'' ⁻¹' {QuotientGroup.mk' A.sixthPowers y} : Set A.G) =
      (fun z => z / y) ⁻¹' (A.sixthPowers : Set A.G) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact QuotientGroup.eq_iff_div_mem
  rw [he]
  exact (sixthPowers_measurable A).preimage
    ((continuous_id : Continuous (fun z : A.G => z)).div' continuous_const).measurable

theorem classMask_measurable : Measurable (fun y : R.A.G =>
    if QuotientGroup.mk' R.A.sixthPowers y ∈ R.probe.correction.B then (1 : ℂ) else 0) := by
  letI := class_measurableSingleton R.A
  letI := R.A.V_finite
  exact (measurable_of_finite (fun q : R.A.V =>
    if q ∈ R.probe.correction.B then (1 : ℂ) else 0)).comp
      (measurable_quotient_mk'' (s := QuotientGroup.leftRel R.A.sixthPowers))

private theorem correctionLS_continuous :
    Continuous (R.A.correctionLS R.probe.correction.Λ R.probe.correction.G
      R.probe.correction.η_id) := by
  unfold SArithmeticData.correctionLS SArithmeticData.ideleSInverseProduct
  have hθ := SArithmeticData.CorrectionAssembly.correctionTheta_continuous R.A
    R.probe.correction.Λ R.probe.correction.G R.probe.correction.η_id
    R.probe.correction.Λ_continuous R.probe.correction.G_continuous
    R.probe.correction.eta_continuous
  apply Continuous.mul
  · apply continuous_finsetProd
    intro w hw
    exact (hθ.comp ((SArithmeticData.CorrectionTopology.infinite_embedding_continuous w).comp
      ((continuous_apply w).comp continuous_fst))).inv
  · apply continuous_finsetProd
    intro v hv
    exact (hθ.comp ((SArithmeticData.CorrectionTopology.finite_embedding_continuous v.val).comp
      ((continuous_apply v).comp continuous_snd))).inv

theorem branch_measurable {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) : Measurable (P.branch v) := by
  letI := class_measurableSingleton R.A
  letI := R.A.V_finite
  have hH : Measurable (fun q : R.A.V =>
      R.σ (((R.A.H_S6 (QuotientGroup.mk' R.A.sixthPowers (R.A.diagonal
        (R.probe.unitReps.representative v).val)) q : Fˣ) : F))) :=
    measurable_of_finite _
  have hc := hH.comp (measurable_quotient_mk'' (s := QuotientGroup.leftRel R.A.sixthPowers))
  have hLS : Measurable (fun y : R.A.G =>
      (R.A.correctionLS R.probe.correction.Λ R.probe.correction.G
        R.probe.correction.η_id y : ℂ)) :=
    (continuous_subtype_val.comp (correctionLS_continuous R)).measurable
  convert hLS.mul hc using 1
  funext y
  rw [P.branch_global]
  exact congrArg (_ * ·) (congrArg (fun r : rootsOfUnity 6 F => R.σ ((r : Fˣ) : F))
    (R.A.H_S6_on_representatives (R.A.diagonal (R.probe.unitReps.representative v).val) y)).symm

def sheetMultiplier {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) (y : R.A.G) : ℂ :=
  (if QuotientGroup.mk' R.A.sixthPowers y ∈ R.probe.correction.B then 1 else 0) *
    (P.branch v y)⁻¹

theorem sheetMultiplier_measurable {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) : Measurable (sheetMultiplier R P v) :=
  (classMask_measurable R).mul (branch_measurable R P v).inv

theorem sheetMultiplier_norm_le {Q : AdmissibleFlatSources R} (P : Packet R Q)
    (v : R.A.UnitQuotient) (y : R.A.G) : ‖sheetMultiplier R P v y‖ ≤ 1 := by
  unfold sheetMultiplier
  split_ifs <;> simp [branch_norm_one R P]

theorem localIdele_continuous : Continuous (localIdele R) := by
  have hi (v : KPHilbert.Place F) : Continuous (KPRationalAdelicSplitting.localIdele F v) := by
    cases v with
    | inl w =>
      apply Continuous.units_map
      change Continuous (fun x : w.Completion =>
        (Pi.mulSingle w x, (1 : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)))
      exact (continuous_mulSingle w).prodMk continuous_const
    | inr q =>
      apply Continuous.units_map
      let s : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) := {q}ᶜ
      have hs : Filter.cofinite ≤ Filter.principal s :=
        Filter.le_principal_iff.mpr (Set.finite_singleton q).compl_mem_cofinite
      let f : q.adicCompletion F → RestrictedProduct (fun w => w.adicCompletion F)
          (fun w => (w.adicCompletionIntegers F : Set _)) (Filter.principal s) := fun x =>
        ⟨Pi.mulSingle q x, by
          intro w hw
          have hwq : w ≠ q := hw
          simpa [Pi.mulSingle_eq_of_ne hwq] using (w.adicCompletionIntegers F).one_mem⟩
      have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr
        (continuous_mulSingle q)
      exact continuous_const.prodMk ((RestrictedProduct.continuous_inclusion hs).comp hf)
  unfold localIdele
  apply Continuous.mul
  · apply continuous_finsetProd
    intro w hw
    exact (hi (Sum.inl w)).comp ((continuous_apply w).comp continuous_fst)
  · apply continuous_finsetProd
    intro p hp
    exact (hi (Sum.inr p.val)).comp ((continuous_apply p).comp continuous_snd)

theorem signedArgument_continuous (m : ThetaReflectionData.Row R.A) (b : Bool)
    (d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property)) :
    Continuous (fun y => signedArgument R m b y d) := by
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover
      F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  unfold signedArgument diagonal
  exact (continuous_const.mul
    ((pglA_continuous R.A).comp
      (localIdele_continuous R))).mul continuous_const

theorem orbitSheet_measurable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (i : OrbitIndex R) (l : PositiveAxis) : Measurable (orbitSheet R C v m b i l) := by
  have hm : Measurable (fun z : Sheet R.A l => sheetMultiplier R C.packet v z.val) :=
    (sheetMultiplier_measurable R C.packet v).comp measurable_subtype_coe
  have hd : Measurable (fun z : Sheet R.A l =>
      ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
        digitWeight R m d * orbitFrequencyValue R C.sources C.realization v i
          (signedArgument R m b z.val d)) := by
    apply Finset.measurable_sum
    intro d hd
    exact measurable_const.mul (((orbitFrequencyValue_continuous R C.realization v i).comp
      ((signedArgument_continuous R m b d).comp continuous_subtype_val)).measurable)
  convert hm.mul hd using 1
  rfl

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.SheetIntegrability
section






noncomputable section
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open ThetaExpansion.SignedExpansion
open scoped NumberField Classical ENNReal
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem sheet_digit_majorant_integrable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (i : OrbitIndex R) (l : PositiveAxis) :
    letI := C.transport.groupHaar_isHaar;
    Integrable (fun z : Sheet R.A l =>
      ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
        ‖digitWeight R m d * orbitFrequencyValue R C.sources C.realization v i
          (signedArgument R m b z.val d)‖)
      (pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l) := by
  letI := C.transport.groupHaar_isHaar
  exact integrable_finsetSum Finset.univ
    (fun d _ => C.absolute.orbit_sheet_integrable v m b i d l)

theorem orbitSheet_hasFiniteIntegral {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (i : OrbitIndex R) (l : PositiveAxis) :
    letI := C.transport.groupHaar_isHaar;
    HasFiniteIntegral (orbitSheet R C v m b i l)
      (pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l) := by
  letI := C.transport.groupHaar_isHaar
  have h := (sheet_digit_majorant_integrable R C v m b i l).hasFiniteIntegral
  exact h.mono (Filter.Eventually.of_forall (fun z =>
    (orbitSheet_norm_le R C v m b i l z).trans (le_abs_self _)))

theorem orbitSheet_integrable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (i : OrbitIndex R) (l : PositiveAxis) :
    letI := C.transport.groupHaar_isHaar;
    Integrable (orbitSheet R C v m b i l)
      (pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l) :=
  ⟨(orbitSheet_measurable R C v m b i l).aestronglyMeasurable,
    orbitSheet_hasFiniteIntegral R C v m b i l⟩

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.SmoothingMajorants
section







noncomputable section
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open ThetaExpansion.SignedExpansion
open scoped NumberField Classical ENNReal
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def smoothingMajorant {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) (i : OrbitIndex R) (t : PositiveAxis) : ℝ := by
  letI := C.transport.groupHaar_isHaar
  exact ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
    ∫ z : Sheet R.A ⟨t.val / Z, div_pos t.property hZ⟩,
      ‖C.packet.kernel t.val * digitWeight R m d *
        orbitFrequencyValue R C.sources C.realization v i
          (signedArgument R m b z.val d)‖
      ∂pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar
        ⟨t.val / Z, div_pos t.property hZ⟩

theorem smoothingMajorant_nonneg {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) (i : OrbitIndex R) (t : PositiveAxis) :
    0 ≤ smoothingMajorant R C v m b Z hZ i t := by
  unfold smoothingMajorant
  exact Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => norm_nonneg _))

theorem smoothingMajorant_integrable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) (i : OrbitIndex R) :
    Integrable (smoothingMajorant R C v m b Z hZ i) positiveHaar := by
  letI := C.transport.groupHaar_isHaar
  exact integrable_finsetSum Finset.univ
    (fun d _ => C.absolute.orbit_smoothing_integrable v m b Z hZ i d)

theorem smoothingMajorant_integral_summable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun i : OrbitIndex R =>
      ∫ t, smoothingMajorant R C v m b Z hZ i t ∂positiveHaar) := by
  letI := C.transport.groupHaar_isHaar
  have he (i : OrbitIndex R) :
      (∫ t, smoothingMajorant R C v m b Z hZ i t ∂positiveHaar) =
      ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
        ∫ t : PositiveAxis, ∫ z : Sheet R.A ⟨t.val / Z, div_pos t.property hZ⟩,
          ‖C.packet.kernel t.val * digitWeight R m d *
            orbitFrequencyValue R C.sources C.realization v i
              (signedArgument R m b z.val d)‖
          ∂pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar
            ⟨t.val / Z, div_pos t.property hZ⟩ ∂positiveHaar := by
    unfold smoothingMajorant
    exact integral_finsetSum _
      (fun d _ => C.absolute.orbit_smoothing_integrable v m b Z hZ i d)
  simp_rw [he]
  exact C.absolute.orbit_pregrouping v m b Z hZ

theorem mul_orbitSheet_integral_norm_le {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) (i : OrbitIndex R) (t : PositiveAxis) :
    letI := C.transport.groupHaar_isHaar;
    (∫ z, ‖C.packet.kernel t.val * orbitSheet R C v m b i
      ⟨t.val / Z, div_pos t.property hZ⟩ z‖
      ∂pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar
        ⟨t.val / Z, div_pos t.property hZ⟩) ≤
      smoothingMajorant R C v m b Z hZ i t := by
  letI := C.transport.groupHaar_isHaar
  let l : PositiveAxis := ⟨t.val / Z, div_pos t.property hZ⟩
  let k := C.packet.kernel t.val
  have hc := (orbitSheet_integrable R C v m b i l).const_mul k
  have hd := (sheet_digit_majorant_integrable R C v m b i l).const_mul ‖k‖
  calc
    _ ≤ ∫ z : Sheet R.A l, ‖k‖ *
        ∑ d : ThetaDigitAverage.Dig (ThetaDigitAverage.rowPrimes R.A m.val m.property),
          ‖digitWeight R m d * orbitFrequencyValue R C.sources C.realization v i
            (signedArgument R m b z.val d)‖
        ∂pregroupingSheetHaar R.A C.packet.v₀ C.transport.groupHaar l := by
      apply integral_mono hc.norm hd
      intro z
      dsimp only
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (orbitSheet_norm_le R C v m b i l z) (norm_nonneg k)
    _ = smoothingMajorant R C v m b Z hZ i t := by
      rw [integral_const_mul, integral_finsetSum _ (fun d _ =>
        C.absolute.orbit_sheet_integrable v m b i d l), Finset.mul_sum]
      unfold smoothingMajorant
      apply Finset.sum_congr rfl
      intro d _
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by simp only [k, norm_mul, mul_assoc])

theorem smoothingIntegrand_norm_le {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) (i : OrbitIndex R) (t : PositiveAxis) :
    ‖C.packet.kernel t.val * orbitIntegral R C v m b i
      ⟨t.val / Z, div_pos t.property hZ⟩‖ ≤
      smoothingMajorant R C v m b Z hZ i t := by
  letI := C.transport.groupHaar_isHaar
  rw [orbitIntegral, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (mul_orbitSheet_integral_norm_le R C v m b Z hZ i t)

theorem orbitTerm_norm_summable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun i : OrbitIndex R => ‖orbitTerm R C v m b Z hZ i‖) := by
  apply (smoothingMajorant_integral_summable R C v m b Z hZ).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro i
  exact norm_integral_le_of_norm_le
    (smoothingMajorant_integrable R C v m b Z hZ i)
    (Filter.Eventually.of_forall (smoothingIntegrand_norm_le R C v m b Z hZ i))

theorem smoothingIntegrand_hasFiniteIntegral {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) (i : OrbitIndex R) :
    HasFiniteIntegral (fun t : PositiveAxis => C.packet.kernel t.val *
      orbitIntegral R C v m b i ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar := by
  exact (smoothingMajorant_integrable R C v m b Z hZ i).hasFiniteIntegral.mono
    (Filter.Eventually.of_forall (fun t =>
      (smoothingIntegrand_norm_le R C v m b Z hZ i t).trans (le_abs_self _)))

theorem smoothingIntegrand_integrable_of_aestronglyMeasurable
    {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) (i : OrbitIndex R)
    (hm : AEStronglyMeasurable (fun t : PositiveAxis => C.packet.kernel t.val *
      orbitIntegral R C v m b i ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar) :
    Integrable (fun t : PositiveAxis => C.packet.kernel t.val *
      orbitIntegral R C v m b i ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar :=
  ⟨hm, smoothingIntegrand_hasFiniteIntegral R C v m b Z hZ i⟩

theorem smoothingMajorant_summable_ae {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) :
    ∀ᵐ t ∂positiveHaar, Summable (fun i : OrbitIndex R =>
      smoothingMajorant R C v m b Z hZ i t) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : Countable Fˣ := Units.val_injective.countable
  letI : Countable (OrbitIndex R) := Countable.of_equiv Fˣ (orbitFrequencyEquiv R).symm
  exact AbsoluteIntegration.summable_majorant_ae
    (smoothingMajorant_integrable R C v m b Z hZ)
    (smoothingMajorant_nonneg R C v m b Z hZ)
    (smoothingMajorant_integral_summable R C v m b Z hZ)

theorem smoothingIntegrand_integral_norm_summable
    {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z)
    (hm : ∀ i, AEStronglyMeasurable (fun t : PositiveAxis => C.packet.kernel t.val *
      orbitIntegral R C v m b i ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar) :
    Summable (fun i : OrbitIndex R => ∫ t : PositiveAxis,
      ‖C.packet.kernel t.val * orbitIntegral R C v m b i
        ⟨t.val / Z, div_pos t.property hZ⟩‖ ∂positiveHaar) := by
  apply (smoothingMajorant_integral_summable R C v m b Z hZ).of_nonneg_of_le
    (fun i => integral_nonneg (fun _ => norm_nonneg _))
  intro i
  exact integral_mono
    (smoothingIntegrand_integrable_of_aestronglyMeasurable R C v m b Z hZ i (hm i)).norm
    (smoothingMajorant_integrable R C v m b Z hZ i)
    (smoothingIntegrand_norm_le R C v m b Z hZ i)

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.ProductCoordinateSmoothingIntegrability
section






set_option synthInstance.maxHeartbeats 160000

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
namespace DedekindZetaZeroFree.OrbitExpansion
open MomentSources NumberField MeasureTheory ThetaProfileHaarSheets ThetaSheetExactUnfolding
open ThetaExpansion.SignedExpansion
open scoped NumberField Classical Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

theorem sheetCoordinate_continuous (v₀ : InfinitePlace F) (Z : ℝ) (hZ : 0 < Z) :
    Continuous (fun p : PositiveAxis × R.A.G1 =>
      (sheetTranslation R.A v₀ ⟨p.1.val / Z, div_pos p.1.property hZ⟩ p.2).val) := by
  have hc : Continuous (fun p : PositiveAxis × R.A.G1 =>
      ((⟨p.1.val / Z, div_pos p.1.property hZ⟩ : PositiveAxis), p.2)) :=
    (((continuous_subtype_val.comp continuous_fst).div_const Z).subtype_mk _).prodMk
      continuous_snd
  have h := (normSplit R.A v₀).continuous.comp hc
  have he : (fun p : PositiveAxis × R.A.G1 =>
      (sheetTranslation R.A v₀ ⟨p.1.val / Z, div_pos p.1.property hZ⟩ p.2).val) =
      (normSplit R.A v₀) ∘ (fun p : PositiveAxis × R.A.G1 =>
        ((⟨p.1.val / Z, div_pos p.1.property hZ⟩ : PositiveAxis), p.2)) := by
    funext p
    rfl
  rw [he]
  exact h

theorem masked_orbit_product_integrable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) (i : OrbitIndex R) :
    letI := C.transport.groupHaar_isHaar;
    Integrable (fun p : PositiveAxis × R.A.G1 => C.packet.kernel p.1.val *
      orbitSheet R C v m b i ⟨p.1.val / Z, div_pos p.1.property hZ⟩
        (sheetTranslation R.A C.packet.v₀ ⟨p.1.val / Z, div_pos p.1.property hZ⟩ p.2))
      (positiveHaar.prod ((kernelHaar R.A C.packet.v₀ C.transport.groupHaar).restrict
        (pregroupingDomain R.A).carrier)) := by
  letI := C.transport.groupHaar_isHaar
  have hi := integrable_finsetSum Finset.univ
    (fun d _ => C.absolute.orbit_product_integrable v m b Z hZ i d)
  have hm := (sheetMultiplier_measurable R C.packet v).comp
    (sheetCoordinate_continuous R C.packet.v₀ Z hZ).measurable
  have h := hi.mul_bdd hm.aestronglyMeasurable (c := 1)
    (Filter.Eventually.of_forall (fun p => sheetMultiplier_norm_le R C.packet v _))
  convert h using 1
  funext p
  simp only [orbitSheet, Function.comp_apply, sheetMultiplier, Pi.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  ring

theorem smoothingIntegrand_integrable {N : TraceHaarTransport R} (C : JointUpperVanishingSources R N)
    (v : R.A.UnitQuotient) (m : ThetaReflectionData.Row R.A) (b : Bool)
    (Z : ℝ) (hZ : 0 < Z) (i : OrbitIndex R) :
    Integrable (fun t : PositiveAxis => C.packet.kernel t.val *
      orbitIntegral R C v m b i ⟨t.val / Z, div_pos t.property hZ⟩) positiveHaar := by
  letI := C.transport.groupHaar_isHaar
  letI : LocallyCompactSpace R.A.G1 := (NormSheetsCoordinates.normOne_geometry R.A).1
  letI : SecondCountableTopology R.A.G1 := (NormSheetsCoordinates.normOne_geometry R.A).2
  have h := (masked_orbit_product_integrable R C v m b Z hZ i).integral_prod_left
  convert h using 1
  funext t
  rw [orbitIntegral, ← integral_const_mul, pregroupingSheetHaar_eq_map,
    (sheetTranslation R.A C.packet.v₀ ⟨t.val / Z, div_pos t.property hZ⟩).measurableEmbedding.integral_map]

end DedekindZetaZeroFree.OrbitExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.TensorProducts.LocalCompactsAndScalarSlots
section






noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.TensorSeedSource
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def integerCompacts (q : KPFinitePlace F) :
    TopologicalSpace.PositiveCompacts (q.adicCompletion F) where
  carrier := (valuation (q.adicCompletion F)).integer
  isCompact' := IsNonarchimedeanLocalField.isCompact_closedBall (q.adicCompletion F) 1
  interior_nonempty' := by
    rw [(valuation (q.adicCompletion F)).isOpen_integer.interior_eq]
    exact ⟨0, by simp⟩

def localData (R : PrincipalMellin.ActualRecipe S η) (q : KPFinitePlace F) :
    MomentSources.LocalImageData R q where
  inducing := KPLocalExceptionalConstruction.actualCanonicalInducing F R.A.zeta12
    R.A.primitive_zeta12 q
    (Classical.choice (KPExceptionalRaw.exists_rawFiniteInducingData F R.A.zeta12
      R.A.primitive_zeta12 q))
  haar := Measure.addHaarMeasure (integerCompacts q)
  haar_integer := Measure.addHaarMeasure_self

def bad (R : PrincipalMellin.ActualRecipe S η) : Finset (KPHilbert.Place F) :=
  Finset.univ.image Sum.inl ∪ R.A.Sf.image Sum.inr

theorem bad_exact (R : PrincipalMellin.ActualRecipe S η) (p : KPHilbert.Place F) :
    p ∈ bad R ↔ (∃ w : InfinitePlace F, p = Sum.inl w) ∨
      (∃ q : KPFinitePlace F, p = Sum.inr q ∧ q ∈ R.A.Sf) := by
  simp only [bad, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨w, hw⟩ | ⟨q, hq, he⟩)
    · exact Or.inl ⟨w, hw.symm⟩
    · exact Or.inr ⟨q, he.symm, hq⟩
  · rintro (⟨w, hw⟩ | ⟨q, he, hq⟩)
    · exact Or.inl ⟨w, hw.symm⟩
    · exact Or.inr ⟨q, hq, he.symm⟩

theorem finiteSet_nonempty (A : SArithmeticData F) : A.Sf.Nonempty := by
  let p : Ideal ℤ := Ideal.span {(2 : ℤ)}
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : p.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  obtain ⟨P, hP, hpP⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral p (S := 𝓞 F)
  letI := hP
  letI := hpP
  let v : HeightOneSpectrum (𝓞 F) := ⟨P, inferInstance,
    Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)⟩
  have h2 : (2 : 𝓞 F) ∈ v.asIdeal := by
    change (2 : 𝓞 F) ∈ P
    simpa using (Ideal.mem_of_liesOver P p (2 : ℤ)).mp
      (Ideal.subset_span (by simp [p]))
  refine ⟨v, A.above_six v ?_⟩
  convert P.mul_mem_left (3 : 𝓞 F) h2 using 1 <;> norm_num [v]

def scalarSlot (R : PrincipalMellin.ActualRecipe S η) : R.A.Sf :=
  ⟨(finiteSet_nonempty R.A).choose, (finiteSet_nonempty R.A).choose_spec⟩

end DedekindZetaZeroFree.FourierContinuation.TensorSeedSource

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.ZeroTensorRealization
section







noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.TensorSeedSource
open MomentSources TensorActionSource
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

def zeroSeed (D : JointRealizedFlatSources R N) : TensorSeed R N := by
  letI : Infinite (KPFinitePlace F) := finitePlaces_infinite F
  letI : Infinite (KPHilbert.Place F) := Infinite.of_injective
    (Sum.inr : KPFinitePlace F → KPHilbert.Place F) Sum.inr_injective
  letI : Subsingleton (RestrictedTensorSimple.Core (actualLocal R (localData R))
    (fun _ => 0) (bad R)) := zeroReferenceCore_subsingleton _ _
  refine {
    aligned := D.aligned
    transport := D.transport
    transport_exact := D.transport_exact
    sources := zeroSources D.sources
    realization := zeroRealization D.sources D.realization
    finiteData := localData R
    references := fun _ => 0
    bad := bad R
    bad_exact := bad_exact R
    scalarSlot := scalarSlot R
    coreMap := 0
    selected := fun _ => 0
    selected_eq := ?_
    selected_frozen_stage := ?_
    core_injective := ?_
    regular := ?_ }
  · intro v; rfl
  · intro v
    refine ⟨⟨bad R, le_rfl⟩, fun _ => 0, rfl, ?_⟩
    exact Subsingleton.elim _ _
  · intro x y _
    exact Subsingleton.elim _ _
  · intro x
    exact Submodule.zero_mem _

theorem tensorSeed_nonempty (prior : Nonempty (JointRealizedFlatSources R N)) :
    Nonempty (TensorSeed R N) := by
  obtain ⟨D⟩ := prior
  exact ⟨zeroSeed D⟩

end DedekindZetaZeroFree.FourierContinuation.TensorSeedSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.RestrictedTensors.ReferenceNonvanishing
section







noncomputable section
open scoped Classical NumberField
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.DetectedDictionary
open MomentSources TensorActionSource
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (M : ∀ q, LocalImageData R q)

theorem finite_preimage_nonzero (q : KPFinitePlace F) :
    ∃ f : plusLocal R M (Sum.inr q),
      finiteSourceQuotient R M q f ≠ 0 := by
  have hA := (KPRankOneShellRepair.actual_zero_maps_nonzero F R.A.zeta12
    R.A.primitive_zeta12 q (M q).inducing (M q).inducing.polarization
    (M q).haar (M q).haar_integer).1
  by_contra hn
  push_neg at hn
  apply hA
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  exact congrArg Subtype.val (hn f)

def finiteReferenceSource (q : KPFinitePlace F) : plusLocal R M (Sum.inr q) :=
  (finite_preimage_nonzero R M q).choose

def finiteReference (q : KPFinitePlace F) : actualLocal R M (Sum.inr q) :=
  finiteSourceQuotient R M q (finiteReferenceSource R M q)

theorem finiteReference_ne_zero (q : KPFinitePlace F) :
    finiteReference R M q ≠ 0 :=
  (finite_preimage_nonzero R M q).choose_spec

def complexReferenceSource : KPLiteralTensor.harmonicPlus :=
  ⟨KPCplxPrincipalSeriesCharts.sphericalSection
      KPCplxPrincipalSeriesCharts.positiveParameter, by
    apply Submodule.mem_iSup_of_mem 0
    rw [KPCplxIntertwinerEigenvalues.harmonicKType_zero_eq_span]
    exact Submodule.mem_span_singleton_self _⟩

def complexReference : KPGlobalResidualConstruction.complexCore :=
  KPLiteralTensor.harmonicQuotient complexReferenceSource

theorem complexReference_ne_zero : complexReference ≠ 0 := by
  intro h
  have he := congrArg (fun f : KPGlobalResidualConstruction.complexCore => f.val 1) h
  change KPCplxIntertwinerEigenvalues.standardIntertwiner (1 : ℂˣ)
    (KPCplxPrincipalSeriesCharts.sphericalSection
      KPCplxPrincipalSeriesCharts.positiveParameter) 1 = 0 at he
  rw [KPCplxIntertwinerEigenvalues.standardIntertwiner_spherical] at he
  change (3 * KPCplxCharacterHaar.characterScale (1 : ℂˣ) / 2 : ℂ) *
    KPCplxPrincipalSeriesCharts.sphericalSection
      KPCplxPrincipalSeriesCharts.negativeParameter 1 = 0 at he
  rw [KPCplxPrincipalSeriesCharts.sphericalSection_one, mul_one] at he
  have hp := KPCplxCharacterHaar.characterScale_pos (1 : ℂˣ)
  have hr := congrArg Complex.re he
  norm_num at hr
  linarith

def referenceSource (p : KPHilbert.Place F) : plusLocal R M p := by
  cases p with
  | inl w => exact complexReferenceSource
  | inr q => exact finiteReferenceSource R M q

def reference (p : KPHilbert.Place F) : actualLocal R M p :=
  sourceQuotient R M p (referenceSource R M p)

theorem reference_ne_zero (p : KPHilbert.Place F) : reference R M p ≠ 0 := by
  cases p with
  | inl w => exact complexReference_ne_zero
  | inr q => exact finiteReference_ne_zero R M q

end DedekindZetaZeroFree.FourierContinuation.DetectedDictionary

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.TensorRealization.ScalarCore
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources FourierContinuation
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem tensorSeed_nonempty
    (R : PrincipalMellin.ActualRecipe S η) (hR : RootAligned R)
    (N : TraceHaarTransport R) (prior : Nonempty (JointRealizedFlatSources R N)) :
    Nonempty (TensorSeed R N) := by

  exact TensorSeedSource.tensorSeed_nonempty prior
end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Quotients.ReferenceCoordinates
section






noncomputable section
open scoped Classical NumberField
open NumberField
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FourierContinuation.DetectedDictionary
open MomentSources TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (M : ∀ q, LocalImageData R q)

abbrev ReferencePoint : KPHilbert.Place F → Type
  | Sum.inl _ => KPCplxCharacterHaar.ComplexGL2
  | Sum.inr q => KPLocalExceptionalConstruction.ActualCover F R.A.zeta12 R.A.primitive_zeta12 q ×
      KPLocalExceptionalConstruction.actualTorus F R.A.zeta12 R.A.primitive_zeta12 q

def referenceEvaluation (p : KPHilbert.Place F) :
    ReferencePoint R p → actualLocal R M p →ₗ[ℂ] ℂ := by
  cases p with
  | inl w =>
      exact fun g => {
        toFun := fun y => y.val.val g
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
  | inr q =>
      exact fun a => {
        toFun := fun y => (y.val.val a.1).val a.2
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }

theorem referenceEvaluation_separates (p : KPHilbert.Place F)
    (y : actualLocal R M p) (hy : ∀ a, referenceEvaluation R M p a y = 0) : y = 0 := by
  cases p with
  | inl w =>
      apply Subtype.ext
      apply Subtype.ext
      funext g
      exact hy g
  | inr q =>
      apply Subtype.ext
      apply Subtype.ext
      funext g
      apply Subtype.ext
      funext t
      exact hy (g, t)

theorem exists_reference_coordinate (p : KPHilbert.Place F) :
    ∃ a : ReferencePoint R p, referenceEvaluation R M p a (reference R M p) ≠ 0 := by
  by_contra h
  push_neg at h
  exact reference_ne_zero R M p (referenceEvaluation_separates R M p _ h)

def referenceCoordinate (p : KPHilbert.Place F) : ReferencePoint R p :=
  (exists_reference_coordinate R M p).choose

def referenceForm (p : KPHilbert.Place F) : actualLocal R M p →ₗ[ℂ] ℂ :=
  (referenceEvaluation R M p (referenceCoordinate R M p) (reference R M p))⁻¹ •
    referenceEvaluation R M p (referenceCoordinate R M p)

@[simp] theorem referenceForm_reference (p : KPHilbert.Place F) :
    referenceForm R M p (reference R M p) = 1 := by
  simp only [referenceForm, LinearMap.smul_apply, smul_eq_mul]
  exact inv_mul_cancel₀ (exists_reference_coordinate R M p).choose_spec

def sourceReferenceForm (p : KPHilbert.Place F) : plusLocal R M p →ₗ[ℂ] ℂ :=
  (referenceForm R M p).comp (sourceQuotient R M p)

@[simp] theorem sourceReferenceForm_reference (p : KPHilbert.Place F) :
    sourceReferenceForm R M p (referenceSource R M p) = 1 :=
  referenceForm_reference R M p

theorem sourceReferenceForm_kernel (p : KPHilbert.Place F)
    (x : plusLocal R M p) (hx : sourceQuotient R M p x = 0) :
    sourceReferenceForm R M p x = 0 := by
  change referenceForm R M p (sourceQuotient R M p x) = 0
  rw [hx, map_zero]

end DedekindZetaZeroFree.FourierContinuation.DetectedDictionary

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.LocalSpectralWeights
section







noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPAdelicCoverRestrictedProduct ThetaExpansion KPGlobalTorusFiniteStages
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def awayHeight (q : KPFinitePlace F) (g : Raw R.A) : ℝ :=
  ∑ᶠ (v) (_ : v ≠ Sum.inr q), rawLocalLog R P C g v

theorem rawLocalLog_local_left (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) (g : Raw R.A)
    (v : KPHilbert.Place F) (hv : v ≠ Sum.inr q) :
    rawLocalLog R P C (localToRestricted F ζ hζ (Sum.inr q) a * g) v =
      rawLocalLog R P C g v := by
  have he : (localToRestricted F ζ hζ (Sum.inr q) a * g) v = g v := by
    simp only [RestrictedProduct.mul_apply, localToRestricted,
      RestrictedProduct.mulSingleMonoidHom_apply, RestrictedProduct.coe_mulSingle_apply,
      Pi.mulSingle_eq_of_ne hv, one_mul]
  cases v <;> dsimp only [rawLocalLog] <;> rw [he]

theorem awayHeight_local_left (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) (g : Raw R.A) :
    awayHeight R P C q (localToRestricted F ζ hζ (Sum.inr q) a * g) =
      awayHeight R P C q g := by
  unfold awayHeight
  apply finsum_congr
  intro v
  apply finsum_congr
  intro hv
  exact rawLocalLog_local_left R P C q a g v hv

theorem height_eq_local_add_away (q : KPFinitePlace F) (g : Raw R.A) :
    iwasawaLogHeight R (scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) =
      rawLocalLog R P C g (Sum.inr q) + awayHeight R P C q g := by
  rw [(rawLocalLog_finite_and_height R P C g).2]
  exact (add_finsum_cond_ne (Sum.inr q)
    (rawLocalLog_finite_and_height R P C g).1).symm

theorem spectralWeight_local_left (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) (g : Raw R.A) (s : ℂ) :
    Complex.exp (s * (iwasawaLogHeight R (scalarQuotient F ζ hζ
      (amalgamation F ζ hζ (localToRestricted F ζ hζ (Sum.inr q) a * g))) : ℂ)) =
      Complex.exp (s * (awayHeight R P C q g : ℂ)) *
        Complex.exp (s * (Real.log (LocalCompactChange.forwardAbs F ζ hζ q (C.canonical q)
          (finiteIntegralIwasawa R P C q)
          (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (a * g (Sum.inr q)))) : ℂ)) := by
  rw [height_eq_local_add_away R P C q, awayHeight_local_left R P C q a g,
    Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]
  simp only [rawLocalLog, RestrictedProduct.mul_apply, localToRestricted,
    RestrictedProduct.mulSingleMonoidHom_apply, RestrictedProduct.coe_mulSingle_apply,
    Pi.mulSingle_eq_same]

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Scattering.SpectralSlices
section







noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPLocalExceptionalConstruction KPLocalPrincipalSeries
open KPRankOneShellRepair KPAdelicCoverRestrictedProduct ThetaExpansion
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue
open _root_.DedekindZetaZeroFree.KPLocalStoneVonNeumann renaming inducedCosetEquiv → inducedCosetEquiv
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def integralCompactProfile (q : KPFinitePlace F)
    (f : Plus R.A P C (Sum.inr q)) (s : ℂ) :
    compactPicture (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus :=
  LocalCompactChange.correctedCompact F ζ hζ q (C.canonical q)
    (C.canonical q).iwasawa (finiteIntegralIwasawa R P C q) (C.polarization q) s
      ((compactTrivialization (C.canonical q).borel (C.polarization q)
        (C.canonical q).iwasawa .plus 0).symm f)

def integralSpectralSection (q : KPFinitePlace F)
    (f : Plus R.A P C (Sum.inr q)) (s : ℂ) :
    sectionSpace (C.canonical q).borel (C.polarization q) .plus s :=
  compactTrivialization (C.canonical q).borel (C.polarization q)
    (C.canonical q).iwasawa .plus s (integralCompactProfile R P C q f s)

theorem integralSpectralSection_value (q : KPFinitePlace F)
    (f : Plus R.A P C (Sum.inr q)) (s : ℂ) (g : ActualCover F ζ hζ q) :
    (integralSpectralSection R P C q f s).val g =
      Complex.exp (s * (Real.log (LocalCompactChange.forwardAbs F ζ hζ q (C.canonical q)
        (finiteIntegralIwasawa R P C q) g) : ℂ)) • f.val g := by
  have h := LocalCompactChange.correctedCompact_displacement F ζ hζ q (C.canonical q)
    (C.canonical q).iwasawa (finiteIntegralIwasawa R P C q) (C.polarization q)
    ((compactTrivialization (C.canonical q).borel (C.polarization q)
      (C.canonical q).iwasawa .plus 0).symm f) s g
  simpa only [integralSpectralSection, integralCompactProfile,
    LinearEquiv.apply_symm_apply] using h

theorem coreFlatInsertion_scattering_stage
    (t : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : t.val, Plus R.A P C j.val) (g : Raw R.A)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ t.val)
    (hg : ∀ v, v ∉ t.val → localValue R.A P C v (g v) (plusReference R.A P C v) = reference R.A P C v)
    (s : ℂ) (y : q.adicCompletion F) :
    (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ t
      (PiTensorProduct.tprod ℂ x))).val s
      (scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inr q) (finiteScatteringRaw R.A q y)) *
        scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) =
      Complex.exp (s * (awayHeight R P C q g : ℂ)) *
        rationalSlotContraction R.A P C t q hq
          (fun j => localValue R.A P C j.val (g j.val) (x j))
          ((integralSpectralSection R P C q (x ⟨Sum.inr q,hq⟩) s).val
            ((C.canonical q).borel.liftedW⁻¹ *
              (C.canonical q).borel.upperRoot (Multiplicative.ofAdd y) *
                KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (g (Sum.inr q)))) := by
  simp only [coreFlatInsertion, scalarTwist, quotientCoreEvaluator,
    LinearMap.coe_mk, AddHom.coe_mk]
  change Complex.exp (s * (iwasawaLogHeight R _ : ℂ)) * quotientCoreValue R.A P C _ _ = _
  change Complex.exp (s * (iwasawaLogHeight R
    (scalarQuotient F ζ hζ (amalgamation F ζ hζ
      (localToRestricted F ζ hζ (Sum.inr q) (finiteScatteringRaw R.A q y))) *
        scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) : ℂ)) *
      quotientCoreValue R.A P C _
        (scalarQuotient F ζ hζ (amalgamation F ζ hζ
          (localToRestricted F ζ hζ (Sum.inr q) (finiteScatteringRaw R.A q y))) *
            scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) = _
  simp only [← map_mul]
  rw [quotientCoreValue_raw,
    spectralWeight_local_left R P C q (finiteScatteringRaw R.A q y) g s]
  have hraw := rawCoreInsertion_scattering_stage R.A P C t x g q hq hg y
  simp only [rawCoreInsertion, LinearMap.coe_mk, AddHom.coe_mk] at hraw
  rw [hraw, integralSpectralSection_value, map_smul, smul_eq_mul]
  unfold rationalScatteringSlice
  rw [map_mul, finiteScatteringRaw_quotient]
  ring

theorem spectral_forward_contraction (q : KPFinitePlace F)
    (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (q.adicCompletion F)).integer : Set _) = 1)
    (s : ℂ) (hs : KPRankOneShellContinuation.convergenceHalfPlane .plus s)
    (f : sectionSpace (C.canonical q).borel (C.polarization q) .plus s)
    (g : ActualCover F ζ hζ q)
    (L : LocalFiber F ζ hζ P C q →ₗ[ℂ] ℂ) :
    let out := KPRankOneShellContinuation.transportToSections (q.adicCompletion F)
      (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus s
      (actualCanonicalContinued F q ζ hζ (C.canonical q) (C.polarization q) μ hμ .plus s) f
    Integrable (fun y => L (f.val ((C.canonical q).borel.liftedW⁻¹ *
      (C.canonical q).borel.upperRoot (Multiplicative.ofAdd y) * g))) μ ∧
    (∫ y, L (f.val ((C.canonical q).borel.liftedW⁻¹ *
      (C.canonical q).borel.upperRoot (Multiplicative.ofAdd y) * g)) ∂μ) = L (out.val g) := by
  dsimp only
  let J := actualTorus F ζ hζ q ⧸ (C.polarization q).L.comap (C.canonical q).heisenberg.π
  letI : Fintype J := Fintype.ofFinite _
  let e : LocalFiber F ζ hζ P C q ≃ₗ[ℂ] (J → ℂ) :=
    inducedCosetEquiv ((C.polarization q).L.comap (C.canonical q).heisenberg.π)
      (C.polarization q).ωL.toMonoidHom
  let b (j : J) := e.symm (Pi.single j 1)
  have hex (w : LocalFiber F ζ hζ P C q) : w = ∑ j : J, e w j • b j := by
    apply e.injective
    simp only [map_sum, map_smul, b, LinearEquiv.apply_symm_apply]
    conv_lhs => rw [← Finset.univ_sum_single (e w)]
    apply Finset.sum_congr rfl
    intro j _
    funext k
    simp [Pi.single_apply]
  let v (y : q.adicCompletion F) := f.val ((C.canonical q).borel.liftedW⁻¹ *
    (C.canonical q).borel.upperRoot (Multiplicative.ofAdd y) * g)
  let out := (KPRankOneShellContinuation.transportToSections (q.adicCompletion F)
    (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus s
    (actualCanonicalContinued F q ζ hζ (C.canonical q) (C.polarization q) μ hμ .plus s) f).val g
  have hcoord (j : J) : Integrable (fun y => e (v y) j) μ ∧ (∫ y, e (v y) j ∂μ) = e out j := by
    let h := Function.surjInv (QuotientGroup.mk'_surjective
      ((C.polarization q).L.comap (C.canonical q).heisenberg.π)) j
    refine ⟨actualCanonicalContinued_integrable F q ζ hζ (C.canonical q)
      (C.polarization q) μ hμ .plus s hs f g h, ?_⟩
    have hi := actualContinued_section_eq_integral F ζ hζ q (C.canonical q)
      (C.polarization q) μ hμ (actualFamilyUniformizer F q)
      (actualFamilyUniformizer_spec F q) .plus s hs f g h
    exact hi.symm
  have he : (fun y => L (v y)) = (fun y => ∑ j : J, e (v y) j * L (b j)) := by
    funext y
    conv_lhs => rw [hex (v y)]
    simp only [map_sum, map_smul, smul_eq_mul]
  change Integrable (fun y => L (v y)) μ ∧ (∫ y, L (v y) ∂μ) = L out
  rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => (hcoord j).1.mul_const _), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (hcoord j).1.mul_const _)]
  simp_rw [integral_mul_const, (hcoord _).2]
  conv_rhs => rw [hex out]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem coreFlatInsertion_scattering_stage_integral
    (t : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : t.val, Plus R.A P C j.val) (g : Raw R.A)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ t.val)
    (hg : ∀ v, v ∉ t.val → localValue R.A P C v (g v) (plusReference R.A P C v) = reference R.A P C v)
    (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (q.adicCompletion F)).integer : Set _) = 1)
    (s : ℂ) (hs : KPRankOneShellContinuation.convergenceHalfPlane .plus s) :
    let arg := fun y => scalarQuotient F ζ hζ
      (localInjection F ζ hζ (Sum.inr q) (finiteScatteringRaw R.A q y)) *
        scalarQuotient F ζ hζ (amalgamation F ζ hζ g)
    let f := integralSpectralSection R P C q (x ⟨Sum.inr q,hq⟩) s
    let out := KPRankOneShellContinuation.transportToSections (q.adicCompletion F)
      (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus s
      (actualCanonicalContinued F q ζ hζ (C.canonical q) (C.polarization q) μ hμ .plus s) f
    Integrable (fun y => (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ t
      (PiTensorProduct.tprod ℂ x))).val s (arg y)) μ ∧
    (∫ y, (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ t
      (PiTensorProduct.tprod ℂ x))).val s (arg y) ∂μ) =
      Complex.exp (s * (awayHeight R P C q g : ℂ)) *
        rationalSlotContraction R.A P C t q hq
          (fun j => localValue R.A P C j.val (g j.val) (x j))
          (out.val (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (g (Sum.inr q)))) := by
  dsimp only
  have he := funext (fun y => coreFlatInsertion_scattering_stage R P C t x g q hq hg s y)
  rw [he]
  have hi := spectral_forward_contraction R P C q μ hμ s hs
    (integralSpectralSection R P C q (x ⟨Sum.inr q,hq⟩) s)
    (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (g (Sum.inr q)))
    (rationalSlotContraction R.A P C t q hq
      (fun j => localValue R.A P C j.val (g j.val) (x j)))
  exact ⟨hi.1.const_mul _, (integral_const_mul _ _).trans (congrArg (fun z =>
    Complex.exp (s * (awayHeight R P C q g : ℂ)) * z) hi.2)⟩

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Scattering.AdelicCoordinates
section








noncomputable section
open scoped Classical NumberField
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPAdelicCoverRestrictedProduct
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_localAdele → eval_localAdele
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem finiteScatteringRaw_unsigned (q : KPFinitePlace F) (y : q.adicCompletion F) :
    finiteScatteringRaw A q (-y) * KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (-1) =
      KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q) *
        KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) y := by
  have hn := KPCorrectedBruhatLifts.upper_diagonal F ζ hζ (Sum.inr q) (-y) (-1)
  simp only [Units.val_neg, Units.val_one, div_neg, div_one, neg_neg] at hn
  have hw : (KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q))⁻¹ =
      KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q) := by
    apply inv_eq_of_mul_eq_one_left
    simpa only [pow_two] using KPStandardLocalRootLifts.W_sq F ζ hζ (Sum.inr q)
  unfold finiteScatteringRaw KPRankOneOpenCellKernel.signedWeylRaw
  rw [mul_inv_rev, hw, mul_assoc, hn]
  group

def scatteringComplement (q : KPFinitePlace F) (u : KPAdeles F) (g : Raw A) : Raw A :=
  localToRestricted F ζ hζ (Sum.inr q)
    (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (-1) *
      (KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q))⁻¹) *
    KPRationalAdelicSplitting.WTuple F ζ hζ * KPGlobalTorusFunctionData.rootTuple F ζ hζ u * g

theorem scattering_raw_split (q : KPFinitePlace F) (u : KPAdeles F)
    (hu : adeleEval F (Sum.inr q) u = 0) (y : q.adicCompletion F) (g : Raw A) :
    KPRationalAdelicSplitting.WTuple F ζ hζ *
      KPGlobalTorusFunctionData.rootTuple F ζ hζ
        (u + KPRationalAdelicSplitting.localAdele F (Sum.inr q) y) * g =
    localToRestricted F ζ hζ (Sum.inr q) (finiteScatteringRaw A q (-y)) *
      scatteringComplement A q u g := by
  apply RestrictedProduct.ext
  intro v
  by_cases hv : v = Sum.inr q
  · subst v
    simp only [RestrictedProduct.mul_apply, scatteringComplement,
      localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
      RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_eq_same]
    change KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q) *
      KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q)
        (adeleEval F (Sum.inr q) (u + KPRationalAdelicSplitting.localAdele F (Sum.inr q) y)) *
      g (Sum.inr q) = _
    rw [map_add, hu, eval_localAdele, Pi.single_eq_same, zero_add]
    change _ = finiteScatteringRaw A q (-y) *
      ((KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (-1) *
        (KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q))⁻¹) *
        KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q) *
        KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) (adeleEval F (Sum.inr q) u) * g (Sum.inr q))
    rw [hu, KPStandardLocalRootLifts.N_zero, mul_one]
    calc
      _ = (finiteScatteringRaw A q (-y) * KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (-1)) *
          g (Sum.inr q) := by rw [finiteScatteringRaw_unsigned]
      _ = _ := by group
  · simp only [RestrictedProduct.mul_apply, scatteringComplement,
      localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
      RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_eq_of_ne hv, one_mul]
    change KPStandardLocalRootLifts.W F ζ hζ v *
      KPStandardLocalRootLifts.N F ζ hζ v
        (adeleEval F v (u + KPRationalAdelicSplitting.localAdele F (Sum.inr q) y)) * g v =
      KPStandardLocalRootLifts.W F ζ hζ v *
        KPStandardLocalRootLifts.N F ζ hζ v (adeleEval F v u) * g v
    rw [map_add, eval_localAdele, Pi.single_eq_of_ne hv, add_zero]

section Spectral
open KPGlobalTorusFiniteStages MomentSources
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

theorem coreFlatInsertion_original_slice
    (x : RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C))
    (q : KPFinitePlace F) (u : KPAdeles F) (hu : adeleEval F (Sum.inr q) u = 0)
    (y : q.adicCompletion F) (g : Raw R.A) (z : ℂ) :
    (coreFlatInsertion R P C x).val z
      (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
        KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
          (u + KPRationalAdelicSplitting.localAdele F (Sum.inr q) y) *
        scalarQuotient F R.A.zeta12 R.A.primitive_zeta12 (amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)) =
    (coreFlatInsertion R P C x).val z
      (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) (finiteScatteringRaw R.A q (-y))) *
      scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (amalgamation F R.A.zeta12 R.A.primitive_zeta12 (scatteringComplement R.A q u g))) := by
  change (coreFlatInsertion R P C x).val z
    (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (amalgamation F R.A.zeta12 R.A.primitive_zeta12 (KPRationalAdelicSplitting.WTuple F R.A.zeta12 R.A.primitive_zeta12)) *
      scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (amalgamation F R.A.zeta12 R.A.primitive_zeta12 (KPGlobalTorusFunctionData.rootTuple F R.A.zeta12 R.A.primitive_zeta12 _)) *
      scalarQuotient F R.A.zeta12 R.A.primitive_zeta12 (amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)) = _
  change _ = (coreFlatInsertion R P C x).val z
    (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (amalgamation F R.A.zeta12 R.A.primitive_zeta12 (localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) _)) *
      scalarQuotient F R.A.zeta12 R.A.primitive_zeta12 (amalgamation F R.A.zeta12 R.A.primitive_zeta12 _))
  simp only [← map_mul]
  rw [scattering_raw_split R.A q u hu y g]

attribute [local irreducible] coreFlatInsertion
set_option backward.isDefEq.respectTransparency true

theorem coreFlatInsertion_original_slice_integrable
    (N : TraceHaarTransport R)
    (t : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : t.val, Plus R.A P C j.val)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ t.val)
    (u : KPAdeles F) (hu : adeleEval F (Sum.inr q) u = 0)
    (g : Raw R.A) (z : ℂ)
    (hz : KPRankOneShellContinuation.convergenceHalfPlane .plus z) :
    MeasureTheory.Integrable (fun y : q.adicCompletion F =>
      (coreFlatInsertion R P C (RestrictedTensorSimple.stageInclusion _ _ _ t
        (PiTensorProduct.tprod ℂ x))).val z
        (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
          KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
            (u + KPRationalAdelicSplitting.localAdele F (Sum.inr q) y) *
          scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
            (amalgamation F R.A.zeta12 R.A.primitive_zeta12 g))) (N.finiteHaar q) := by
  open MeasureTheory in
    let b := scatteringComplement R.A q u g
    obtain ⟨d, hd⟩ := exists_reference_stage R.A P C b
    let T : RestrictedTensorSimple.Level (bad R.A P C) :=
      ⟨t.val ∪ d.val, t.property.trans Finset.subset_union_left⟩
    have htT : t ≤ T := Finset.subset_union_left
    let X : ∀ j : T.val, Plus R.A P C j.val :=
      fun j => if hj : j.val ∈ t.val then x ⟨j.val,hj⟩ else plusReference R.A P C j.val
    have hT : ∀ v, v ∉ T.val → localValue R.A P C v (b v)
        (plusReference R.A P C v) = reference R.A P C v :=
      fun v hv => hd v (fun h => hv (Finset.mem_union_right _ h))
    have he : RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C)
        (bad R.A P C) t (PiTensorProduct.tprod ℂ x) =
      RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C)
        (bad R.A P C) T (PiTensorProduct.tprod ℂ X) := by
      have hX : RestrictedTensorSimple.transition (Plus R.A P C) (plusReference R.A P C)
          (bad R.A P C) t T htT (PiTensorProduct.tprod ℂ x) = PiTensorProduct.tprod ℂ X := by
        unfold RestrictedTensorSimple.transition
        apply (RestrictedTensorSimple.insert_pure (Plus R.A P C) (plusReference R.A P C) t.val T.val htT x).trans
        congr 1
        funext j
        dsimp only [X]
        split_ifs <;> rfl
      exact (Module.DirectLimit.of_f (hij := htT)).symm.trans
        (congrArg (RestrictedTensorSimple.stageInclusion _ _ _ T) hX)
    let μ := Measure.addHaarMeasure (TensorSeedSource.integerCompacts q)
    have hμ : μ ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1 :=
      Measure.addHaarMeasure_self
    have hi := coreFlatInsertion_scattering_stage_integral R P C T X b q (htT hq) hT μ hμ z hz
    have htr := traceHaar_eq_smul_unit R N P C q μ hμ
    have htrace : Integrable (fun y => (coreFlatInsertion R P C
        (RestrictedTensorSimple.stageInclusion _ _ _ T (PiTensorProduct.tprod ℂ X))).val z
        (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) (finiteScatteringRaw R.A q y)) *
          scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
            (amalgamation F R.A.zeta12 R.A.primitive_zeta12 b))) (N.finiteHaar q) := by
      rw [htr]
      exact hi.1.smul_measure ENNReal.ofReal_ne_top
    letI : (N.finiteHaar q).IsAddHaarMeasure := N.finiteHaar_add q
    have hneg := (Measure.measurePreserving_neg (N.finiteHaar q)).integrable_comp_of_integrable htrace
    simpa only [Function.comp_def, b, ← he, ← coreFlatInsertion_original_slice R P C _ q u hu] using hneg

theorem coreFlatInsertion_original_stage_integral
    (N : TraceHaarTransport R)
    (t : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : t.val, Plus R.A P C j.val)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ t.val)
    (u : KPAdeles F) (hu : adeleEval F (Sum.inr q) u = 0)
    (g : Raw R.A)
    (hg : ∀ v, v ∉ t.val → localValue R.A P C v
      (scatteringComplement R.A q u g v) (plusReference R.A P C v) = reference R.A P C v)
    (μ : MeasureTheory.Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
    (z : ℂ) (hz : KPRankOneShellContinuation.convergenceHalfPlane .plus z) :
    let b := scatteringComplement R.A q u g
    let f := integralSpectralSection R P C q (x ⟨Sum.inr q,hq⟩) z
    let out := KPRankOneShellContinuation.transportToSections (q.adicCompletion F)
      (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus z
      (KPRankOneShellRepair.actualCanonicalContinued F q R.A.zeta12 R.A.primitive_zeta12
        (C.canonical q) (C.polarization q) μ hμ .plus z) f
    (∫ y : q.adicCompletion F, (coreFlatInsertion R P C
      (RestrictedTensorSimple.stageInclusion _ _ _ t (PiTensorProduct.tprod ℂ x))).val z
      (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
        KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
          (u + KPRationalAdelicSplitting.localAdele F (Sum.inr q) y) *
        scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)) ∂N.finiteHaar q) =
      (PoissonS.integerVolume F q : ℂ) *
        (Complex.exp (z * (awayHeight R P C q b : ℂ)) *
          rationalSlotContraction R.A P C t q hq
            (fun j => localValue R.A P C j.val (b j.val) (x j))
            (out.val (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12
              (Sum.inr q) (b (Sum.inr q))))) := by
  open MeasureTheory in
    dsimp only
    letI := N.finiteHaar_add q
    let b := scatteringComplement R.A q u g
    let k := fun y => (coreFlatInsertion R P C
      (RestrictedTensorSimple.stageInclusion _ _ _ t (PiTensorProduct.tprod ℂ x))).val z
      (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) (finiteScatteringRaw R.A q y)) *
        scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (amalgamation F R.A.zeta12 R.A.primitive_zeta12 b))
    have he : (fun y => (coreFlatInsertion R P C
        (RestrictedTensorSimple.stageInclusion _ _ _ t (PiTensorProduct.tprod ℂ x))).val z
        (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
          KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
            (u + KPRationalAdelicSplitting.localAdele F (Sum.inr q) y) *
          scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
            (amalgamation F R.A.zeta12 R.A.primitive_zeta12 g))) = fun y => k (-y) :=
      funext (fun y => coreFlatInsertion_original_slice R P C _ q u hu y g z)
    rw [he, integral_neg_eq_self k (N.finiteHaar q), traceHaar_eq_smul_unit R N P C q μ hμ,
      integral_smul_measure,
      (coreFlatInsertion_scattering_stage_integral R P C t x b q hq hg μ hμ z hz).2,
      ENNReal.toReal_ofReal (PoissonS.integerVolume_pos F q).le]
    rfl

end Spectral
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Scattering.AdelicFubini
section







noncomputable section
open scoped Classical NumberField
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct MomentSources KPLiteralRaw
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (N : TraceHaarTransport R)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C)
  (plusReference R.A P C) (bad R.A P C)
attribute [local irreducible] coreFlatInsertion
set_option backward.isDefEq.respectTransparency true

theorem coreScattering_split_integrable (x : V) (q : KPFinitePlace F)
    (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) (g : G F ζ hζ) :
    letI := N.finiteHaar_add q
    Integrable (fun p : AdditiveCoordinate.Away F q × q.adicCompletion F =>
      (coreFlatInsertion R P C x).val s
        (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ
          (p.1.val + KPRationalAdelicSplitting.localAdele F (Sum.inr q) p.2) * g))
      ((AdditiveCoordinate.awayMeasure F q (N.finiteHaar q)).prod (N.finiteHaar q)) := by
  letI := N.finiteHaar_add q
  exact (AdditiveCoordinate.join_measurePreserving F q (N.finiteHaar q)).integrable_comp_of_integrable
    (coreScattering_integrable R P C x s hs g)

theorem coreScattering_fubini (x : V) (q : KPFinitePlace F)
    (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) (g : G F ζ hζ) :
    letI := N.finiteHaar_add q
    coreScattering R P C x s g =
      ∫ u : AdditiveCoordinate.Away F q,
        (∫ y : q.adicCompletion F, (coreFlatInsertion R P C x).val s
          (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ
            (u.val + KPRationalAdelicSplitting.localAdele F (Sum.inr q) y) * g) ∂N.finiteHaar q)
        ∂AdditiveCoordinate.awayMeasure F q (N.finiteHaar q) := by
  letI := N.finiteHaar_add q
  let e : (AdditiveCoordinate.Away F q × q.adicCompletion F) ≃ₜ KPAdeles F :=
    { toEquiv := (AdditiveCoordinate.join F q).toEquiv
      continuous_toFun := AdditiveCoordinate.continuous_join F q
      continuous_invFun := AdditiveCoordinate.continuous_join_symm F q }
  have hi := coreScattering_split_integrable R P C N x q s hs g
  have he := (AdditiveCoordinate.join_measurePreserving F q (N.finiteHaar q)).integral_comp
    e.measurableEmbedding
    (fun y => (coreFlatInsertion R P C x).val s
      (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ y * g))
  exact he.symm.trans (integral_prod _ hi)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Scattering.FiniteFiberKernel
section







noncomputable section
open scoped Classical NumberField
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct MomentSources KPLiteralRaw
open KPLocalExceptionalConstruction KPLocalPrincipalSeries KPRankOneShellRepair
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (N : TraceHaarTransport R)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
attribute [local irreducible] coreFlatInsertion
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000

theorem scatteringComplement_at_slot (q : KPFinitePlace F) (u : KPAdeles F)
    (hu : adeleEval F (Sum.inr q) u = 0) (g : Raw R.A) :
    scatteringComplement R.A q u g (Sum.inr q) =
      KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (-1) * g (Sum.inr q) := by
  simp only [scatteringComplement, RestrictedProduct.mul_apply,
    localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
    RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_eq_same]
  change (_ * (KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q))⁻¹) *
    KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q) *
    KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) (adeleEval F (Sum.inr q) u) *
    g (Sum.inr q) = _
  rw [hu, KPStandardLocalRootLifts.N_zero, mul_one]
  group

def scatteringSlotOutput (q : KPFinitePlace F)
    (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
    (s : ℂ) (g : Raw R.A) (f : Plus R.A P C (Sum.inr q)) :
    LocalFiber F ζ hζ P C q :=
  (KPRankOneShellContinuation.transportToSections (q.adicCompletion F)
    (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus s
    (actualCanonicalContinued F q ζ hζ (C.canonical q) (C.polarization q) μ hμ .plus s)
    (integralSpectralSection R P C q f s)).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (-1) * g (Sum.inr q)))

theorem scatteringSlotOutput_zero (q : KPFinitePlace F)
    (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
    (g : Raw R.A) (f : Plus R.A P C (Sum.inr q)) :
    scatteringSlotOutput R P C q μ hμ 0 g f =
      (actualCanonicalForwardMap F ζ hζ q (C.canonical q) (C.polarization q) μ hμ f).val
        (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
          (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (-1) * g (Sum.inr q))) := by
  have hf : integralSpectralSection R P C q f 0 = f := by
    apply Subtype.ext
    funext a
    rw [integralSpectralSection_value]
    simp
  unfold scatteringSlotOutput
  rw [hf]
  apply Subtype.ext
  funext h
  change (inducingAction (C.canonical q).borel (C.polarization q) .minus (-0)
    ((C.canonical q).iwasawa.borelPart _)
    ((actualCanonicalContinued F q ζ hζ (C.canonical q) (C.polarization q) μ hμ .plus 0
      ((compactTrivialization (C.canonical q).borel (C.polarization q)
        (C.canonical q).iwasawa .plus 0).symm f)).val
      ((C.canonical q).iwasawa.compactPart _))).val h = _
  rw [neg_zero]
  change _ = ((actualCanonicalForwardLinear F ζ hζ q
    (C.canonical q) (C.polarization q) μ hμ f).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (-1) * g (Sum.inr q)))).val h
  rw [forwardIntegralLinear_eq_continuationWitness]
  rfl

theorem coreFlatInsertion_original_slice_kernel
    (t : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : t.val, Plus R.A P C j.val)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ t.val)
    (u : KPAdeles F) (hu : adeleEval F (Sum.inr q) u = 0)
    (g : Raw R.A)
    (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
    (z : ℂ) (hz : KPRankOneShellContinuation.convergenceHalfPlane .plus z)
    (hx : scatteringSlotOutput R P C q μ hμ z g (x ⟨Sum.inr q,hq⟩) = 0) :
    (∫ y : q.adicCompletion F, (coreFlatInsertion R P C
      (RestrictedTensorSimple.stageInclusion _ _ _ t (PiTensorProduct.tprod ℂ x))).val z
      (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ
        (u + KPRationalAdelicSplitting.localAdele F (Sum.inr q) y) *
        scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) ∂N.finiteHaar q) = 0 := by
  let b := scatteringComplement R.A q u g
  obtain ⟨d, hd⟩ := exists_reference_stage R.A P C b
  let T : RestrictedTensorSimple.Level (bad R.A P C) :=
    ⟨t.val ∪ d.val, t.property.trans Finset.subset_union_left⟩
  have htT : t ≤ T := Finset.subset_union_left
  let X : ∀ j : T.val, Plus R.A P C j.val :=
    fun j => if hj : j.val ∈ t.val then x ⟨j.val,hj⟩ else plusReference R.A P C j.val
  have hXq : X ⟨Sum.inr q,htT hq⟩ = x ⟨Sum.inr q,hq⟩ := dif_pos hq
  have hT : ∀ v, v ∉ T.val → localValue R.A P C v (b v)
      (plusReference R.A P C v) = reference R.A P C v :=
    fun v hv => hd v (fun h => hv (Finset.mem_union_right _ h))
  have he : RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C)
      (bad R.A P C) t (PiTensorProduct.tprod ℂ x) =
      RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C)
        (bad R.A P C) T (PiTensorProduct.tprod ℂ X) := by
    have htrans : RestrictedTensorSimple.transition (Plus R.A P C) (plusReference R.A P C)
        (bad R.A P C) t T htT (PiTensorProduct.tprod ℂ x) = PiTensorProduct.tprod ℂ X := by
      unfold RestrictedTensorSimple.transition
      apply (RestrictedTensorSimple.insert_pure (Plus R.A P C) (plusReference R.A P C)
        t.val T.val htT x).trans
      congr 1
      funext j
      dsimp only [X]
      split_ifs <;> rfl
    exact (Module.DirectLimit.of_f (hij := htT)).symm.trans
      (congrArg (RestrictedTensorSimple.stageInclusion _ _ _ T) htrans)
  rw [he]
  rw [coreFlatInsertion_original_stage_integral R P C N T X q (htT hq) u hu g hT μ hμ z hz]
  have harg := scatteringComplement_at_slot R q u hu g
  have hout : (KPRankOneShellContinuation.transportToSections (q.adicCompletion F)
      (C.canonical q).borel (C.polarization q) (C.canonical q).iwasawa .plus z
      (actualCanonicalContinued F q ζ hζ (C.canonical q) (C.polarization q) μ hμ .plus z)
      (integralSpectralSection R P C q (X ⟨Sum.inr q,htT hq⟩) z)).val
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (b (Sum.inr q))) = 0 := by
    rw [hXq]
    change _ = _
    rw [show b (Sum.inr q) = _ from harg]
    exact hx
  rw [hout, map_zero, mul_zero, mul_zero]

theorem coreScattering_slot_kernel (N : TraceHaarTransport R)
    (t : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : t.val, Plus R.A P C j.val)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ t.val) (g : Raw R.A)
    (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
    (z : ℂ) (hz : (1 / 3 : ℝ) < z.re)
    (hx : scatteringSlotOutput R P C q μ hμ z g (x ⟨Sum.inr q,hq⟩) = 0) :
    coreScattering R P C (RestrictedTensorSimple.stageInclusion _ _ _ t
      (PiTensorProduct.tprod ℂ x)) z
      (scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) = 0 := by
  letI := N.finiteHaar_add q
  rw [coreScattering_fubini R P C N _ q z hz]
  have hlocal : KPRankOneShellContinuation.convergenceHalfPlane .plus z := by
    change -(1 / 6 : ℝ) < z.re
    linarith
  have he : (fun u : AdditiveCoordinate.Away F q =>
      ∫ y : q.adicCompletion F, (coreFlatInsertion R P C
        (RestrictedTensorSimple.stageInclusion _ _ _ t (PiTensorProduct.tprod ℂ x))).val z
        (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ
          (u.val + KPRationalAdelicSplitting.localAdele F (Sum.inr q) y) *
          scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) ∂N.finiteHaar q) = 0 := by
    funext u
    exact coreFlatInsertion_original_slice_kernel R P C N t x q hq u.val u.property
      g μ hμ z hlocal hx
  rw [he]
  exact integral_zero _ _

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Scattering.LinearFactorization
section






noncomputable section
open scoped Classical NumberField
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPLiteralRaw KPLocalPrincipalSeries
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C)
  (plusReference R.A P C) (bad R.A P C)
attribute [local irreducible] coreFlatInsertion
set_option backward.isDefEq.respectTransparency true

def coreScatteringLinear (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) (g : G F ζ hζ) :
    V →ₗ[ℂ] ℂ where
  toFun x := coreScattering R P C x s g
  map_add' x y := by
    have he : (fun u : KPAdeles F => (coreFlatInsertion R P C (x+y)).val s
        (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ u * g)) =
        (fun u => (coreFlatInsertion R P C x).val s
          (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ u * g) +
          (coreFlatInsertion R P C y).val s
          (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ u * g)) := by
      funext u
      rw [map_add]
      rfl
    unfold coreScattering
    rw [he]
    exact integral_add (coreScattering_integrable R P C x s hs g)
      (coreScattering_integrable R P C y s hs g)
  map_smul' c x := by
    have he : (fun u : KPAdeles F => (coreFlatInsertion R P C (c • x)).val s
        (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ u * g)) =
        (fun u => c * (coreFlatInsertion R P C x).val s
          (KPRationalAdelicSplitting.pglW F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ u * g)) := by
      funext u
      rw [map_smul]
      rfl
    unfold coreScattering
    rw [he, integral_const_mul]
    rfl

def slotCore (t : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : t.val, Plus R.A P C j.val) (q : KPFinitePlace F)
    (hq : Sum.inr q ∈ t.val) : Plus R.A P C (Sum.inr q) →ₗ[ℂ] V :=
  (RestrictedTensorSimple.stageInclusion _ _ _ t).comp
    ((PiTensorProduct.tprod ℂ).toLinearMap x ⟨Sum.inr q,hq⟩)

@[simp] theorem slotCore_apply (t : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : t.val, Plus R.A P C j.val) (q : KPFinitePlace F)
    (hq : Sum.inr q ∈ t.val) (f : Plus R.A P C (Sum.inr q)) :
    slotCore R P C t x q hq f = RestrictedTensorSimple.stageInclusion _ _ _ t
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q,hq⟩ f)) := rfl

set_option backward.isDefEq.respectTransparency false

def scatteringSlotOutputLinear (q : KPFinitePlace F)
    (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
    (s : ℂ) (g : Raw R.A) :
    Plus R.A P C (Sum.inr q) →ₗ[ℂ] LocalFiber F ζ hζ P C q where
  toFun := scatteringSlotOutput R P C q μ hμ s g
  map_add' f h := by
    simp only [scatteringSlotOutput, integralSpectralSection, integralCompactProfile, map_add]
    rfl
  map_smul' c f := by
    simp only [scatteringSlotOutput, integralSpectralSection, integralCompactProfile, map_smul]
    rfl

theorem scatteringSlotOutputLinear_ker_le (N : MomentSources.TraceHaarTransport R)
    (t : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : t.val, Plus R.A P C j.val) (q : KPFinitePlace F)
    (hq : Sum.inr q ∈ t.val) (g : Raw R.A)
    (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
    (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) :
    (scatteringSlotOutputLinear R P C q μ hμ s g).ker ≤
      ((coreScatteringLinear R P C s hs
        (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ g))).comp
            (slotCore R P C t x q hq)).ker := by
  intro f hf
  change scatteringSlotOutput R P C q μ hμ s g f = 0 at hf
  change coreScattering R P C (slotCore R P C t x q hq f) s _ = 0
  rw [slotCore_apply]
  apply coreScattering_slot_kernel R P C N t _ q hq g μ hμ s hs
  simpa only [Function.update_self] using hf

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Scattering.AnalyticAdjugateFrames
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPLiteralRaw KPLocalPrincipalSeries KPLocalExceptionalConstruction
open KPRankOneShellRepair
open _root_.DedekindZetaZeroFree.KPLocalStoneVonNeumann renaming inducedCosetEquiv → inducedCosetEquiv
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem scatteringSlotOutput_coordinate_analytic (q : KPFinitePlace F)
    (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
    (g : Raw R.A) (f : Plus R.A P C (Sum.inr q))
    (h : actualTorus F ζ hζ q) :
    AnalyticOnNhd ℂ (fun z => (scatteringSlotOutput R P C q μ hμ z g f).val h)
      KPContinuation.spectralDomain := by
  exact KPGlobalResidualKernel.IntertwinerRegularization.FactorizationSources.NormalizedCoordinateAnalyticity.CorrectedOutputAnalytic.finite_corrected_full_right_coordinate_analytic
    F ζ hζ q (C.canonical q) (C.polarization q) (finiteIntegralIwasawa R P C q) μ hμ
    ((compactTrivialization (C.canonical q).borel (C.polarization q)
      (C.canonical q).iwasawa .plus 0).symm f)
    (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (-1) * g (Sum.inr q))) h

theorem scatteringSlotOutput_frame (q : KPFinitePlace F)
    (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
    (g : Raw R.A) :
    ∃ (ι : Type) (_ : Fintype ι) (e : LocalFiber F ζ hζ P C q ≃ₗ[ℂ] (ι → ℂ))
      (tests : ι → Plus R.A P C (Sum.inr q)) (d : ℂ → ℂ)
      (c : Plus R.A P C (Sum.inr q) → ℂ → ι → ℂ),
      AnalyticOnNhd ℂ d KPContinuation.spectralDomain ∧ d 0 = 1 ∧
      (∀ f i, AnalyticOnNhd ℂ (fun z => c f z i) KPContinuation.spectralDomain) ∧
      (∀ f, c f 0 = e (scatteringSlotOutput R P C q μ hμ 0 g f)) ∧
      (∀ z f, d z • scatteringSlotOutput R P C q μ hμ z g f =
        ∑ i, c f z i • scatteringSlotOutput R P C q μ hμ z g (tests i)) := by
  let H := (C.polarization q).L.comap (C.canonical q).heisenberg.π
  let ι := actualTorus F ζ hζ q ⧸ H
  letI : Fintype ι := Fintype.ofFinite _
  letI : DecidableEq ι := Classical.decEq _
  let e : LocalFiber F ζ hζ P C q ≃ₗ[ℂ] (ι → ℂ) :=
    inducedCosetEquiv H (C.polarization q).ωL.toMonoidHom
  let h (i : ι) := Function.surjInv (QuotientGroup.mk'_surjective H) i
  have he (v : LocalFiber F ζ hζ P C q) (i : ι) : e v i = v.val (h i) := rfl
  have ht : ∀ i : ι, ∃ f : Plus R.A P C (Sum.inr q),
      scatteringSlotOutput R P C q μ hμ 0 g f = e.symm (Pi.single i 1) := by
    intro i
    obtain ⟨f, hf⟩ := actualCanonicalForwardMap_evaluation_surjective F ζ hζ q (C.canonical q)
      (C.polarization q) μ hμ
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
        (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (-1) * g (Sum.inr q)))
      (e.symm (Pi.single i 1))
    exact ⟨f, (scatteringSlotOutput_zero R P C q μ hμ g f).trans hf⟩
  choose tests htests using ht
  let A : ℂ → Matrix ι ι ℂ := fun z i j => e (scatteringSlotOutput R P C q μ hμ z g (tests j)) i
  have hA : ∀ i j, AnalyticOnNhd ℂ (fun z => A z i j) KPContinuation.spectralDomain := by
    intro i j
    simp only [A, he]
    exact scatteringSlotOutput_coordinate_analytic R P C q μ hμ g (tests j) (h i)
  have hzero : A 0 = 1 := by
    ext i j
    simp only [A, htests, LinearEquiv.apply_symm_apply, Matrix.one_apply]
    simp [Pi.single_apply, eq_comm]
  have hdet : AnalyticOnNhd ℂ (fun z => (A z).det) KPContinuation.spectralDomain := by
    intro z hz
    simp_rw [Matrix.det_apply]
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply AnalyticAt.const_smul
    apply Finset.analyticAt_fun_prod
    intro i _
    exact hA (σ i) i z hz
  have hadj : ∀ i j, AnalyticOnNhd ℂ (fun z => (A z).adjugate i j) KPContinuation.spectralDomain := by
    intro i j z hz
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply AnalyticAt.const_smul
    apply Finset.analyticAt_fun_prod
    intro k _
    by_cases hk : σ k = j
    · simp only [Matrix.updateRow_self, hk]
      exact analyticAt_const
    · simp only [Matrix.updateRow_ne hk]
      exact hA (σ k) k z hz
  let c : Plus R.A P C (Sum.inr q) → ℂ → ι → ℂ := fun f z =>
    (A z).adjugate.mulVec (e (scatteringSlotOutput R P C q μ hμ z g f))
  have hc : ∀ f i, AnalyticOnNhd ℂ (fun z => c f z i) KPContinuation.spectralDomain := by
    intro f i z hz
    change AnalyticAt ℂ (fun z => ∑ j, (A z).adjugate i j *
      e (scatteringSlotOutput R P C q μ hμ z g f) j) z
    apply Finset.analyticAt_fun_sum
    intro j _
    apply (hadj i j z hz).mul
    simp only [he]
    exact scatteringSlotOutput_coordinate_analytic R P C q μ hμ g f (h j) z hz
  refine ⟨ι, inferInstance, e, tests, fun z => (A z).det, c, hdet, ?_, hc, ?_, ?_⟩
  · change (A 0).det = 1
    rw [hzero, Matrix.det_one]
  · intro f
    simp [c, hzero, Matrix.adjugate_one]
  · intro z f
    have hm : (A z).mulVec (c f z) = (A z).det •
        e (scatteringSlotOutput R P C q μ hμ z g f) := by
      dsimp only [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    apply e.injective
    rw [map_smul, map_sum]
    ext i
    have hi := congrFun hm i
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ j, e (scatteringSlotOutput R P C q μ hμ z g (tests j)) i * c f z j) =
      (A z).det * e (scatteringSlotOutput R P C q μ hμ z g f) i at hi
    rw [← hi]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Scattering.ChamberFrameRelations
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPLiteralRaw KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem coreScattering_chamber_frame (N : MomentSources.TraceHaarTransport R)
    (t : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : t.val, Plus R.A P C j.val) (q : KPFinitePlace F)
    (hq : Sum.inr q ∈ t.val) (g : Raw R.A)
    (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1) :
    ∃ (ι : Type) (_ : Fintype ι)
      (e : LocalFiber F ζ hζ P C q ≃ₗ[ℂ] (ι → ℂ))
      (tests : ι → Plus R.A P C (Sum.inr q)) (d : ℂ → ℂ)
      (c : Plus R.A P C (Sum.inr q) → ℂ → ι → ℂ),
      AnalyticOnNhd ℂ d KPContinuation.spectralDomain ∧ d 0 = 1 ∧
      (∀ f i, AnalyticOnNhd ℂ (fun z => c f z i) KPContinuation.spectralDomain) ∧
      (∀ f, c f 0 = e (scatteringSlotOutput R P C q μ hμ 0 g f)) ∧
      (∀ z, (1 / 3 : ℝ) < z.re → ∀ f,
        d z * coreScattering R P C (slotCore R P C t x q hq f) z
          (scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) =
        ∑ i, c f z i * coreScattering R P C (slotCore R P C t x q hq (tests i)) z
          (scalarQuotient F ζ hζ (amalgamation F ζ hζ g))) := by
  obtain ⟨ι, hi, e, tests, d, c, hd, hd0, hc, hc0, hframe⟩ :=
    scatteringSlotOutput_frame R P C q μ hμ g
  letI : Fintype ι := hi
  refine ⟨ι, hi, e, tests, d, c, hd, hd0, hc, hc0, ?_⟩
  intro z hz f
  let A := scatteringSlotOutputLinear R P C q μ hμ z g
  let H := (coreScatteringLinear R P C z hz
    (scalarQuotient F ζ hζ (amalgamation F ζ hζ g))).comp
      (slotCore R P C t x q hq)
  have hk : A.ker ≤ H.ker := scatteringSlotOutputLinear_ker_le R P C N t x q hq g μ hμ z hz
  have hsumA : A (∑ i, c f z i • tests i) = ∑ i, c f z i • A (tests i) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact A.map_smul _ _
  have hAz : d z • f + (-1 : ℂ) • (∑ i, c f z i • tests i) ∈ A.ker := by
    rw [LinearMap.mem_ker, A.map_add, A.map_smul, A.map_smul, hsumA]
    have hfA : d z • A f = ∑ i, c f z i • A (tests i) := hframe z f
    rw [← hfA]
    simp
  have hHz := hk hAz
  rw [LinearMap.mem_ker] at hHz
  simp only [map_add, map_smul, map_sum, smul_eq_mul, neg_one_mul] at hHz
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg, H, LinearMap.comp_apply,
    coreScatteringLinear, LinearMap.coe_mk, AddHom.coe_mk] using hHz)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.UpperConstantTerm.ForwardKernel
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPLiteralRaw KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem coreResidue_upper_slot_kernel (N : MomentSources.TraceHaarTransport R)
    (t : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : t.val, Plus R.A P C j.val) (q : KPFinitePlace F)
    (hq : Sum.inr q ∈ t.val) (g : Raw R.A)
    (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
    (f : Plus R.A P C (Sum.inr q))
    (hf : scatteringSlotOutput R P C q μ hμ 0 g f = 0) :
    (∫ u : KPAdditiveQuotient F, coreResidue R P C (slotCore R P C t x q hq f)
      (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out u) *
        scalarQuotient F ζ hζ (amalgamation F ζ hζ g))
      ∂KPWildKernelUpperBound.quotientHaar F) = 0 := by
  let G := scalarQuotient F ζ hζ (amalgamation F ζ hζ g)
  obtain ⟨ι, hi, e, tests, d, c, hd, hd0, hc, hc0, hframe⟩ :=
    coreScattering_chamber_frame R P C N t x q hq g μ hμ
  letI : Fintype ι := hi
  obtain ⟨M, B, r, hM, hMch, hr, hrb, hB, hclear, hcenter⟩ :=
    core_scattering_continuation R P C (slotCore R P C t x q hq f) G
  have hex (i : ι) :=
    core_scattering_continuation R P C (slotCore R P C t x q hq (tests i)) G
  choose Mi Bi ri hMi hMich hri hrib hBi hcleari hcenteri using hex
  have h0 : (0 : ℂ) ∈ KPContinuation.spectralDomain := by
    norm_num [KPContinuation.spectralDomain]
  have hger : (fun z => d z * M z) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => ∑ i, c f z i * Mi i z) := by
    apply CompactPeriodAnalyticity.UpperPeriodContinuation.chamber_identity_germ
      (hd.meromorphicOn.mul hM.meromorphicOn)
      (MeromorphicOn.fun_sum (fun i _ => (hc f i).meromorphicOn.mul (hMi i).meromorphicOn))
      KPContinuation.spectralDomain_isConnected.isPreconnected
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ?_ 0 h0
    intro z hz
    change d z * M z = ∑ i, c f z i * Mi i z
    rw [hMch z hz]
    simp_rw [hMich _ z hz]
    exact hframe z hz f
  have hall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i, Bi i z = z * Mi i z := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (hri i)),
      self_mem_nhdsWithin] with z hz hz0
    exact hcleari i z hz hz0
  have hnear : (fun z => d z * B z) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => ∑ i, c f z i * Bi i z) := by
    filter_upwards [hger, hall,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
      with z hger hall hz hz0
    rw [hclear z hz hz0]
    simp_rw [hall]
    calc
      d z * (z * M z) = z * (d z * M z) := by ring
      _ = z * (∑ i, c f z i * Mi i z) := by rw [hger]
      _ = ∑ i, c f z i * (z * Mi i z) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hl : ContinuousAt (fun z => d z * B z) 0 :=
    (hd 0 h0).continuousAt.mul (hB 0 (Metric.mem_ball_self hr)).continuousAt
  have hh : ContinuousAt (fun z => ∑ i, c f z i * Bi i z) 0 := by
    apply AnalyticAt.continuousAt (𝕜 := ℂ)
    apply Finset.analyticAt_fun_sum
    intro i _
    exact (hc f i 0 h0).mul (hBi i 0 (Metric.mem_ball_self (hri i)))
  have heq := ((hl.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hh).mp hnear).eq_of_nhds
  have hc0f : c f 0 = 0 := by rw [hc0, hf, map_zero]
  rw [hd0, one_mul] at heq
  have hB0 : B 0 = 0 := by simpa only [hc0f, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero] using heq
  exact hcenter.symm.trans hB0

theorem coreResidue_upper_finite_kernel (N : MomentSources.TraceHaarTransport R)
    (t : RestrictedTensorSimple.Level (bad R.A P C))
    (x : ∀ j : t.val, Plus R.A P C j.val) (q : KPFinitePlace F)
    (hq : Sum.inr q ∈ t.val)
    (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
    (f : Plus R.A P C (Sum.inr q))
    (hf : KPRankOneShellRepair.actualCanonicalForwardMap F ζ hζ q
      (C.canonical q) (C.polarization q) μ hμ f = 0)
    (g : G F ζ hζ) :
    (∫ u : KPAdditiveQuotient F, coreResidue R P C (slotCore R P C t x q hq f)
      (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out u) * g)
      ∂KPWildKernelUpperBound.quotientHaar F) = 0 := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      apply coreResidue_upper_slot_kernel R P C N t x q hq g μ hμ f
      rw [scatteringSlotOutput_zero, hf]
      rfl

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.UpperConstantTerm.Linearity
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPLiteralRaw ThetaExpansion TensorActionSource
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C)
  (plusReference R.A P C) (bad R.A P C)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem coreResidue_upper_integrable (x : V)
    (μ : Measure (KPAdditiveQuotient F)) (hμ : μ.IsAddHaarMeasure) (g : G F ζ hζ) :
    Integrable (fun u : KPAdditiveQuotient F => coreResidue R P C x
      (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out u) * g)) μ := by
  obtain ⟨r, B, hr, _, _, hB⟩ := core_compact_period_clearing R P C x μ hμ g
  have hres : coreResidue R P C x =
      (ownedLiteralResidueFamily (full_product_compact_iwasawa R)).cleared
        (asLiteralFlat (coreFlatInsertion R P C x)) 0 := by
    change (ownedLiteralResidueFamily (full_product_compact_iwasawa R)).residue
      (literalZeroProfileEquiv (full_product_compact_iwasawa R) (coreFlatInsertion R P C x)) = _
    exact LiteralResidueFamily.residue_flat _ _
  rw [hres]
  exact (hB 0 (Metric.mem_ball_self hr)).1

def coreResidueUpperLinear : V →ₗ[ℂ] Functions F ζ hζ where
  toFun x g := ∫ u : KPAdditiveQuotient F, coreResidue R P C x
    (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out u) * g)
    ∂KPWildKernelUpperBound.quotientHaar F
  map_add' x y := by
    funext g
    simp only [map_add, Pi.add_apply]
    exact integral_add
      (coreResidue_upper_integrable R P C x _ inferInstance g)
      (coreResidue_upper_integrable R P C y _ inferInstance g)
  map_smul' a x := by
    funext g
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul,
      RingHom.id_apply]

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.UpperConstantTerm.FiniteTensorQuotient
section







noncomputable section
open scoped Classical NumberField Topology TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPLiteralRaw KPRankOneShellRepair
open _root_.DedekindZetaZeroFree.KPLiteralResidueKernelTests renaming tensor_kernel_le_span → tensor_kernel_le_span
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] actualCanonicalForwardMap

abbrev FiniteQuotientFiber : KPHilbert.Place F → Type
  | Sum.inl w => Plus R.A P C (Sum.inl w)
  | Sum.inr q => (actualCanonicalForwardMap F ζ hζ q (C.canonical q)
      (C.polarization q) (μ q) (hμ q)).toLinearMap.range

instance finiteQuotientFiberAdd (v : KPHilbert.Place F) :
    AddCommGroup (FiniteQuotientFiber R P C μ hμ v) := by
  cases v with
  | inl w => exact plusAdd R.A P C (Sum.inl w)
  | inr q =>
    letI : AddCommGroup (KPLocalPrincipalSeries.sectionSpace
      (C.canonical q).borel (C.polarization q) .minus 0) := inferInstance
    exact Submodule.addCommGroup _
instance finiteQuotientFiberModule (v : KPHilbert.Place F) :
    Module ℂ (FiniteQuotientFiber R P C μ hμ v) := by
  cases v with
  | inl w => exact plusModule R.A P C (Sum.inl w)
  | inr q =>
    letI : AddCommGroup (KPLocalPrincipalSeries.sectionSpace
      (C.canonical q).borel (C.polarization q) .minus 0) := inferInstance
    exact Submodule.module _

def finiteQuotientMap (v : KPHilbert.Place F) :
    Plus R.A P C v →ₗ[ℂ] FiniteQuotientFiber R P C μ hμ v := by
  cases v with
  | inl w => exact LinearMap.id
  | inr q => exact (actualCanonicalForwardMap F ζ hζ q (C.canonical q)
      (C.polarization q) (μ q) (hμ q)).toLinearMap.rangeRestrict

theorem finiteQuotientMap_surjective (v : KPHilbert.Place F) :
    Function.Surjective (finiteQuotientMap R P C μ hμ v) := by
  cases v with
  | inl w => exact Function.surjective_id
  | inr q => rintro ⟨f,u,rfl⟩; exact ⟨u,rfl⟩

theorem upperStage_finiteQuotient_kernel (N : MomentSources.TraceHaarTransport R)
    (t : RestrictedTensorSimple.Level (bad R.A P C)) :
    (PiTensorProduct.map (fun j : t.val => finiteQuotientMap R P C μ hμ j.val)).ker ≤
      ((coreResidueUpperLinear R P C).comp
        (RestrictedTensorSimple.stageInclusion _ _ _ t)).ker := by
  let A := (coreResidueUpperLinear R P C).comp
    (RestrictedTensorSimple.stageInclusion _ _ _ t)
  have hs : Submodule.span ℂ {v | ∃ x : ∀ j : t.val, Plus R.A P C j.val,
      (∃ j : t.val, finiteQuotientMap R P C μ hμ j.val (x j) = 0) ∧
        PiTensorProduct.tprod ℂ x = v} ≤ A.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, ⟨⟨v,hv⟩, hx⟩, rfl⟩
    change A (PiTensorProduct.tprod ℂ x) = 0
    cases v with
    | inl w =>
      have hx0 : x ⟨Sum.inl w,hv⟩ = 0 := hx
      rw [(PiTensorProduct.tprod ℂ).map_coord_zero _ hx0, map_zero]
    | inr q =>
      have hf : actualCanonicalForwardMap F ζ hζ q (C.canonical q) (C.polarization q)
          (μ q) (hμ q) (x ⟨Sum.inr q,hv⟩) = 0 := by
        exact congrArg Subtype.val hx
      funext g
      change (coreResidueUpperLinear R P C)
        (RestrictedTensorSimple.stageInclusion _ _ _ t (PiTensorProduct.tprod ℂ x)) g = 0
      have he : slotCore R P C t x q hv (x ⟨Sum.inr q,hv⟩) =
          RestrictedTensorSimple.stageInclusion _ _ _ t (PiTensorProduct.tprod ℂ x) := by
        rw [slotCore_apply, Function.update_eq_self]
      rw [← he]
      exact coreResidue_upper_finite_kernel R P C N t x q hv (μ q) (hμ q) _ hf g
  exact (tensor_kernel_le_span
    (fun j : t.val => finiteQuotientMap R P C μ hμ j.val)
    (fun j => finiteQuotientMap_surjective R P C μ hμ j.val)).trans hs

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.FiniteImageQuotients.RestrictedTensorDescent
section






noncomputable section
open scoped Classical NumberField Topology TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPLiteralRaw KPRankOneShellRepair
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
local notation "Q" => FiniteQuotientFiber R P C μ hμ
local notation "e" => plusReference R.A P C
local notation "E" => bad R.A P C
local notation "V" => Plus R.A P C
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

def finiteQuotientReference (v : KPHilbert.Place F) : Q v :=
  finiteQuotientMap R P C μ hμ v (e v)

def finiteStageQuotient (t : RestrictedTensorSimple.Level E) :
    RestrictedTensorSimple.Stage V t.val →ₗ[ℂ] RestrictedTensorSimple.Stage Q t.val :=
  PiTensorProduct.map (fun j : t.val => finiteQuotientMap R P C μ hμ j.val)

theorem finiteStageQuotient_surjective (t : RestrictedTensorSimple.Level E) :
    Function.Surjective (finiteStageQuotient R P C μ hμ t) := by
  intro y
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c y =>
    choose x hx using fun j : t.val => finiteQuotientMap_surjective R P C μ hμ j.val (y j)
    refine ⟨c • PiTensorProduct.tprod ℂ x, ?_⟩
    simp only [finiteStageQuotient, map_smul, PiTensorProduct.map_tprod]
    rw [show (fun j : t.val => finiteQuotientMap R P C μ hμ j.val (x j)) = y from funext hx]
  | add y z hy hz =>
    obtain ⟨x,rfl⟩ := hy
    obtain ⟨w,rfl⟩ := hz
    exact ⟨x+w,map_add _ _ _⟩

theorem finiteStageQuotient_transition (s t : RestrictedTensorSimple.Level E)
    (hst : s ≤ t) (x : RestrictedTensorSimple.Stage V s.val) :
    finiteStageQuotient R P C μ hμ t (RestrictedTensorSimple.transition V e E s t hst x) =
      RestrictedTensorSimple.transition Q (finiteQuotientReference R P C μ hμ) E s t hst
        (finiteStageQuotient R P C μ hμ s x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, RestrictedTensorSimple.transition, RestrictedTensorSimple.insert_pure,
      finiteStageQuotient, PiTensorProduct.map_tprod]
    congr 1
    congr 1
    funext j
    by_cases hj : j.val ∈ s.val
    · simp [hj]
    · simp [hj, finiteQuotientReference]
  | add x y hx hy => simp only [map_add, hx, hy]

def finiteCoreQuotient : RestrictedTensorSimple.Core V e E →ₗ[ℂ]
    RestrictedTensorSimple.Core Q (finiteQuotientReference R P C μ hμ) E :=
  Module.DirectLimit.lift ℂ _ _ _
    (fun t => (RestrictedTensorSimple.stageInclusion Q (finiteQuotientReference R P C μ hμ) E t).comp
      (finiteStageQuotient R P C μ hμ t))
    (by
      intro s t hst x
      simp only [LinearMap.comp_apply, finiteStageQuotient_transition]
      exact Module.DirectLimit.of_f)

theorem finiteCoreQuotient_stage (t : RestrictedTensorSimple.Level E)
    (x : RestrictedTensorSimple.Stage V t.val) :
    finiteCoreQuotient R P C μ hμ (RestrictedTensorSimple.stageInclusion V e E t x) =
      RestrictedTensorSimple.stageInclusion Q (finiteQuotientReference R P C μ hμ) E t
        (finiteStageQuotient R P C μ hμ t x) := by
  unfold finiteCoreQuotient RestrictedTensorSimple.stageInclusion
  rw [Module.DirectLimit.lift_of]
  rfl

theorem finiteCoreQuotient_surjective : Function.Surjective (finiteCoreQuotient R P C μ hμ) := by
  letI : Nonempty (RestrictedTensorSimple.Level E) := ⟨⟨E,le_rfl⟩⟩
  intro y
  obtain ⟨t,y,rfl⟩ := Module.DirectLimit.exists_of y
  obtain ⟨x,rfl⟩ := finiteStageQuotient_surjective R P C μ hμ t y
  exact ⟨RestrictedTensorSimple.stageInclusion V e E t x,
    finiteCoreQuotient_stage R P C μ hμ t x⟩

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.FiniteImageQuotients.ActionCovariance
section






noncomputable section
open scoped Classical NumberField Topology TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPLiteralRaw KPRankOneShellRepair
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Q" => FiniteQuotientFiber R P C μ hμ
local notation "e" => plusReference R.A P C
local notation "E" => bad R.A P C
local notation "V" => Plus R.A P C
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

def finiteQuotientAction (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) : Q (Sum.inr q) →ₗ[ℂ] Q (Sum.inr q) :=
  actualCanonicalImageRepresentation F ζ hζ q (C.canonical q) (C.polarization q)
    (μ q) (hμ q) (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) a)

theorem finiteQuotientMap_finite (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) (x : V (Sum.inr q)) :
    finiteQuotientMap R P C μ hμ (Sum.inr q) (localFiniteAction R P C q a x) =
      finiteQuotientAction R P C μ hμ q a (finiteQuotientMap R P C μ hμ (Sum.inr q) x) := by
  apply Subtype.ext
  exact actualCanonicalForwardLinear_intertwines F ζ hζ q (C.canonical q)
    (C.polarization q) (μ q) (hμ q) _ x

theorem finiteStageQuotient_update_finite (t : RestrictedTensorSimple.Level E)
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ t.val)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) (x : ∀ j : t.val, V j.val) :
    finiteStageQuotient R P C μ hμ t (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q,hq⟩
      (localFiniteAction R P C q a (x ⟨Sum.inr q,hq⟩)))) =
      PiTensorProduct.tprod ℂ (Function.update
        (fun j : t.val => finiteQuotientMap R P C μ hμ j.val (x j)) ⟨Sum.inr q,hq⟩
        (finiteQuotientAction R P C μ hμ q a
          (finiteQuotientMap R P C μ hμ (Sum.inr q) (x ⟨Sum.inr q,hq⟩)))) := by
  rw [finiteStageQuotient, PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases hj : j = ⟨Sum.inr q,hq⟩
  · subst j
    simp only [Function.update_self]
    exact finiteQuotientMap_finite R P C μ hμ q a _
  · simp only [Function.update_of_ne hj]

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.CompactAveraging.UpperConstantTerm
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
theorem constantTerm_average (K : Subgroup (Cover F ζ hζ))
    (hK : IsCompact (K : Set (Cover F ζ hζ))) (ν : Measure K) [IsFiniteMeasure ν]
    (dn : Measure (KPCompactFourier.AdditiveQuotient F)) [IsFiniteMeasure dn]
    (j : Cusps A) (f : Cover F ζ hζ → ℂ) (hf : Continuous f)
    (hr : ∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀ g, f (γ.val*g)=f g)
    :
    ∀g, constantTerm A dn j (ResidualRawAverage.average F ζ hζ K ν f) g =
      ∫k : K, constantTerm A dn j f (g*k.val) ∂ν := by
  let : IsTopologicalGroup (Cover F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro g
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
      (KPCompactFourier.representative F q) * (cuspRepresentative A j)⁻¹ * g)*k.val) ∂ν ∂dn) = _
  simp only [mul_assoc]
  have he := integral_integral_swap (f := fun q k => L (q,k)) hi
  change (∫ q, ∫ k, L (q,k) ∂ν ∂dn) = (∫ k, ∫ q, L (q,k) ∂dn ∂ν) at he
  rw [show (∫ q, ∫ k : K, f (cuspRepresentative A j * (KPGlobalTorusFunctionData.N F ζ hζ
      (KPCompactFourier.representative F q) * ((cuspRepresentative A j)⁻¹ * (g*k.val)))) ∂ν ∂dn) =
      ∫ q, ∫ k, L (q,k) ∂ν ∂dn by simp only [L,mul_assoc], he]
  rfl

open _root_.DedekindZetaZeroFree.KPMsGreenFlux.FiniteSlabActualMean renaming cuspRepresentative_mem_rational → cuspRepresentative_mem_rational

theorem constantTerm_eq_original_upper (j : Cusps A) (f : Cover F ζ hζ → ℂ)
    (hr : ∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀ g, f (γ.val*g)=f g)
    (g : Cover F ζ hζ) :
    constantTerm A (KPWildKernelUpperBound.quotientHaar F) j f g =
      KPGlobalResidualConstruction.upperConstantTerm F ζ hζ
        (KPWildKernelUpperBound.quotientHaar F) f ((cuspRepresentative A j)⁻¹*g) := by
  apply integral_congr_ae
  filter_upwards with q
  simpa only [mul_assoc, KPCompactFourier.representative] using
    hr ⟨cuspRepresentative A j,cuspRepresentative_mem_rational A j⟩
      (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) *
        ((cuspRepresentative A j)⁻¹*g))
theorem original_upper_average (j : Cusps A) (K : Subgroup (Cover F ζ hζ))
    (hK : IsCompact (K : Set (Cover F ζ hζ))) (ν : Measure K) [IsFiniteMeasure ν]
    (f : Cover F ζ hζ → ℂ) (hf : Continuous f)
    (hr : ∀ γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ, ∀ g, f (γ.val*g)=f g)
    (g : Cover F ζ hζ) :
    KPGlobalResidualConstruction.upperConstantTerm F ζ hζ
      (KPWildKernelUpperBound.quotientHaar F)
      (ResidualRawAverage.average F ζ hζ K ν f) g =
    ∫k : K, KPGlobalResidualConstruction.upperConstantTerm F ζ hζ
      (KPWildKernelUpperBound.quotientHaar F) f (g*k.val) ∂ν := by
  have har (γ : KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) (g) :
      ResidualRawAverage.average F ζ hζ K ν f (γ.val*g) =
        ResidualRawAverage.average F ζ hζ K ν f g := by
    apply integral_congr_ae
    filter_upwards with k
    simpa only [mul_assoc] using hr γ (g*k.val)
  have he := constantTerm_average A K hK ν (KPWildKernelUpperBound.quotientHaar F)
    j f hf hr (cuspRepresentative A j*g)
  rw [constantTerm_eq_original_upper A j _ har, inv_mul_cancel_left] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards with k
  rw [constantTerm_eq_original_upper A j f hr]
  congr 1
  simp only [mul_assoc,inv_mul_cancel_left]

end DedekindZetaZeroFree.FourierContinuation.ResidualAverageCusp

end

end
