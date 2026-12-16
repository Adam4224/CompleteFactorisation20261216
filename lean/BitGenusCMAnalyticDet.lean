module

public import BitGenusCMFixedBound

@[expose] public section

/-! The real determinant of a CM multiplication is the product of squared absolute values at the two chosen places. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open BitGenusPeriodic Periods
namespace CM
variable (J : Pairs p a b)

open Periods.Normalized


open Complex in
theorem algebra_norm (z : ℂ) : Algebra.norm ℝ z = ‖z‖^2 := by
  rw [Algebra.norm_eq_matrix_det basisOneI,Matrix.det_fin_two,← normSq_eq_norm_sq,normSq_apply]
  simp [Algebra.leftMulMatrix_eq_repr_mul,coe_basisOneI,coe_basisOneI_repr]

theorem diagonal_det (C : CMChoice R) (u : LPPIntegralClass.CM p a b) :
    (diagonal C u).det = ∏ i, σ C i u := by
  let E := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  have t : LinearMap.toMatrix E E (diagonal C u) = Matrix.diagonal (fun i => σ C i u) := by
    ext i j
    rw [Matrix.diagonal_apply,LinearMap.toMatrix_apply]
    unfold E
    rw [OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,component]
    simp
  rw [← LinearMap.det_toMatrix E,t,Matrix.det_diagonal]

theorem real_det (C : CMChoice R) (u : LPPIntegralClass.CM p a b) :
    ((diagonal C u).restrictScalars ℝ).det = ∏ i, ‖σ C i u‖^2 := by
  rw [LinearMap.det_restrictScalars,diagonal_det,map_prod]
  simp only [algebra_norm]

theorem lattice_det (C : CMChoice R) (n : ℕ) :
    ((BitGenusPeriodic.integral J ^ n - 1).det : ℝ) = ∏ i, ‖σ C i (denominator p a b n)‖^2 := by
  let L := periods C J
  let f := BitGenusPeriodic.integral J ^ n - 1
  let g := (diagonal C (denominator p a b n)).restrictScalars ℝ
  have h (x : J.1.ideal) : g (L.ι x) = L.ι (f x) := by
    change diagonal C _ (vector C J x.val) = vector C J (f x).val
    rw [diagonal_vector,diff_coe]
  have e : (Int.castRingHom ℝ).mapMatrix (LinearMap.toMatrix L.basis L.basis f) =
      LinearMap.toMatrix L.realBasis L.realBasis g := by
    ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Int.coe_castRingHom,
      LinearMap.toMatrix_apply,L.basis_apply,h]
    exact (L.repr i (f (L.basis j))).symm.trans
      (congrArg (fun u : V →ₗ[ℝ] ℝ => u (L.ι (f (L.basis j)))) (L.coord_eq i))
  rw [← real_det,← LinearMap.det_toMatrix L.realBasis,← e,← RingHom.map_det,
    LinearMap.det_toMatrix,Int.coe_castRingHom]

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.lattice_det
