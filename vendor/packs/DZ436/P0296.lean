-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0288
public import DZ436.P0282
public import DZ436.P0279
public import DZ436.P0287
public import DZ436.P0272
public import DZ436.P0260
public import Mathlib
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.CenterInductionDiagonalAction
section






namespace DedekindZetaZeroFree.KPRankOneLiftedDiagonal

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]

private lemma winv (K : Type*) [Field K] : (KubotaRankTwo.w K)⁻¹ = KubotaRankTwo.d K (-1) (-1) * KubotaRankTwo.w K := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
private lemma Xwinv (K : Type*) [Field K] : KubotaRankTwo.X K (KubotaRankTwo.w K)⁻¹ = -1 := by
  rw [winv]
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.mul_apply]
private lemma Xwnw (K : Type*) [Field K] (v : Kˣ) :
    KubotaRankTwo.X K ((KubotaRankTwo.w K)⁻¹ * KubotaRankTwo.n K (-((v⁻¹ : Kˣ) : K)) * (KubotaRankTwo.w K)⁻¹) = -v⁻¹ := by
  rw [winv]
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.mul_apply, Units.ne_zero]

private lemma BoneL (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) 1 a = 1 :=
  KubotaDefectSymbolAlgebra.one_left _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1 a
private lemma BoneR (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) a 1 = 1 :=
  KubotaDefectSymbolAlgebra.one_right _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1 a
private lemma BnegR (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) a (-1) = 1 :=
  (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 a |>.2.1
private lemma sigmanR (g : KubotaRankTwo.GL2 (LocalField F q)) (s : LocalField F q) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q) g (KubotaRankTwo.n (LocalField F q) s) = 1 := by
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, BoneL, BoneR]
private lemma sigww : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
    (KubotaRankTwo.w (LocalField F q)) (KubotaRankTwo.w (LocalField F q))⁻¹ = 1 := by
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, Xwinv, BoneL, BoneR]
private lemma sigwnw (v : (LocalField F q)ˣ) : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
    ((KubotaRankTwo.w (LocalField F q))⁻¹ * KubotaRankTwo.n (LocalField F q) (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q)))
    (KubotaRankTwo.w (LocalField F q))⁻¹ = 1 := by
  simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, Xwnw, KubotaRankTwo.X_mul_n,
    Xwinv, map_mul, map_inv, KubotaRankTwo.det_n, KubotaRankTwo.det_w, inv_one, one_mul,
    mul_one, one_pow]
  have hr : (-v⁻¹) / (-1) = v⁻¹ := by simp
  rw [hr, (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 v⁻¹ |>.1, BoneL]
  simp
private lemma Xdnw (K : Type*) [Field K] (v : Kˣ) (s : K) :
    KubotaRankTwo.X K (KubotaRankTwo.d K (v ^ 2) 1 * KubotaRankTwo.n K s * (KubotaRankTwo.w K)⁻¹) = -1 := by
  rw [winv]
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.mul_apply]
private lemma Bselfpow (a : (LocalField F q)ˣ) (m n : ℤ) :
    KPHilbert.B3 F ζ hζ (Sum.inr q) (a ^ m) (a ^ n) = 1 := by
  let BL (b : (LocalField F q)ˣ) : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := fun x => KPHilbert.B3 F ζ hζ (Sum.inr q) x b
      map_one' := BoneL F ζ hζ q b
      map_mul' := fun x y => (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1 x y b }
  let BR : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := KPHilbert.B3 F ζ hζ (Sum.inr q) a
      map_one' := BoneR F ζ hζ q a
      map_mul' := (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1 a }
  change BL (a ^ n) (a ^ m) = 1
  rw [map_zpow]
  change (BR (a ^ n)) ^ m = 1
  rw [map_zpow]
  change (KPHilbert.B3 F ζ hζ (Sum.inr q) a a ^ n) ^ m = 1
  rw [(KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 a |>.1]
  simp
private lemma BnegL (a : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) (-1) a = 1 := by
  rw [(KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.1, BnegR]
  simp
private lemma sigdnw (v : (LocalField F q)ˣ) (s : LocalField F q) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
      (KubotaRankTwo.d (LocalField F q) (v ^ 2) 1 * KubotaRankTwo.n (LocalField F q) s)
      (KubotaRankTwo.w (LocalField F q))⁻¹ = 1 := by
  simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, Xdnw, KubotaRankTwo.X_mul_n,
    KubotaRankTwo.X_d, Xwinv, map_mul, map_inv, KubotaRankTwo.det_n, KubotaRankTwo.det_w,
    KubotaRankTwo.det_d, inv_one, mul_one, div_one, one_mul, one_pow]
  rw [BnegL, BoneR]
  simp
private lemma Xscalar (K : Type*) [Field K] (v : Kˣ) :
    KubotaRankTwo.X K (Matrix.GeneralLinearGroup.scalar (Fin 2) v) = v := by
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, Matrix.scalar]
private lemma Xscalar_mul (K : Type*) [Field K] (v : Kˣ) (g : KubotaRankTwo.GL2 K) :
    KubotaRankTwo.X K (Matrix.GeneralLinearGroup.scalar (Fin 2) v * g) = v * KubotaRankTwo.X K g := by
  classical
  apply Units.ext
  simp only [KubotaRankTwo.X, Units.val_mk0, Units.val_mul]
  unfold KubotaRankTwo.x
  have he (i j : Fin 2) : (Matrix.GeneralLinearGroup.scalar (Fin 2) v * g) i j = (v : K) * g i j := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.scalar]
  rw [he 1 0, he 1 1]
  simp only [mul_eq_zero, v.ne_zero, false_or]
  split_ifs <;> rfl
private lemma sigscalar (v : (LocalField F q)ˣ) (s : LocalField F q) :
    KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
      (Matrix.GeneralLinearGroup.scalar (Fin 2) v⁻¹)
      (KubotaRankTwo.d (LocalField F q) (v ^ 2) 1 * KubotaRankTwo.n (LocalField F q) ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
        (KubotaRankTwo.w (LocalField F q))⁻¹ * KubotaRankTwo.n (LocalField F q) s) = 1 := by
  change KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
    ((Matrix.GeneralLinearGroup.scalar (Fin 2)) v⁻¹) _ = 1
  unfold KPLocalCover.sigmaTwo KubotaElementaryLastArgument.tau
  simp only [Xscalar_mul, Xscalar,
    KubotaRankTwo.X_mul_n, Xdnw,
    KubotaRankTwo.det,
    Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, inv_one, mul_one]
  have h1 : v⁻¹ * (-1) / v⁻¹ = -1 := by simp
  rw [h1, BnegL]
  have hB : KPHilbert.B3 F ζ hζ (Sum.inr q) (v⁻¹ ^ 2) (v ^ 2) = 1 := by
    convert Bselfpow F ζ hζ q v (-2) 2 using 1 <;> simp
  simp only [map_mul, map_inv, KubotaRankTwo.det_n, KubotaRankTwo.det_w,
    KubotaRankTwo.det_d, inv_one, mul_one, ← inv_pow, hB, one_pow]
private lemma kappa_eq_one (v : (LocalField F q)ˣ) (s : LocalField F q) : kappa F ζ hζ q v s = 1 := by
  rw [kappa, bruhatLeft, bruhatRight, signedWeyl_eq_prescribed_signed]
  have he : ∀ x : (LocalField F q)ˣ,
      (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) x).epsilon = 1 := fun _ => rfl
  have hg : ∀ x : (LocalField F q)ˣ,
      (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) x).g = Matrix.GeneralLinearGroup.scalar (Fin 2) x := fun _ => rfl
  simp only [KPLocalCover.mul_epsilon, KPLocalCover.inv_epsilon, KPLocalCover.mul_g,
    KPLocalCover.inv_g, KPStandardLocalRootLifts.signedW, KPStandardLocalRootLifts.N,
    KPStandardLocalRootLifts.A, he, hg,
    KPLocalCover.sectionMap_epsilon, KPLocalCover.sectionMap_g]
  simp only [sigww F ζ hζ q, sigmanR F ζ hζ q, sigwnw F ζ hζ q,
    sigdnw F ζ hζ q, sigscalar F ζ hζ q, one_mul, mul_one,
    inv_one, div_one]

namespace WeylAux
local notation "K" => LocalField F q
local notation "v" => Sum.inr q
private lemma w_d (y : Kˣ) : KubotaRankTwo.w K * KubotaRankTwo.d K y 1 =
    KPScalarSplitCentral.scalarMatrix F v y *
      (KubotaRankTwo.d K y⁻¹ 1 * KubotaRankTwo.w K) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [KubotaRankTwo.w, KubotaRankTwo.d, Matrix.GeneralLinearGroup.mkOfDetNeZero,
      KPScalarSplitCentral.scalarMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal_apply]
private lemma X_wd (y : Kˣ) :
    KubotaRankTwo.X K (KubotaRankTwo.w K * KubotaRankTwo.d K y 1) = y := by
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, KubotaRankTwo.w, KubotaRankTwo.d,
    Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, y.ne_zero]
private lemma X_dw (y : Kˣ) :
    KubotaRankTwo.X K (KubotaRankTwo.d K y 1 * KubotaRankTwo.w K) = 1 := by
  apply Units.ext
  simp [KubotaRankTwo.X, KubotaRankTwo.x, KubotaRankTwo.w, KubotaRankTwo.d,
    Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]
private lemma B1 (y : Kˣ) : KPHilbert.B3 F ζ hζ v 1 y = 1 :=
  KubotaDefectSymbolAlgebra.one_left _ _ _ (KPHilbert.B3_laws F ζ hζ v).1 y
private lemma B2 (y : Kˣ) : KPHilbert.B3 F ζ hζ v y 1 = 1 :=
  KubotaDefectSymbolAlgebra.one_right _ _ _ (KPHilbert.B3_laws F ζ hζ v).2.1 y
private lemma sigma_wd (y : Kˣ) :
    KPLocalCover.sigmaTwo F ζ hζ v (KubotaRankTwo.w K) (KubotaRankTwo.d K y 1) = 1 := by
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, X_wd,
    B1, B2, (KPHilbert.B3_laws F ζ hζ v).2.2.2.2.2]
private lemma sigma_dw (y : Kˣ) :
    KPLocalCover.sigmaTwo F ζ hζ v (KubotaRankTwo.d K y 1) (KubotaRankTwo.w K) = 1 := by
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, X_dw,
    B1, B2]
private lemma sigma_scalar_dw (y : Kˣ) :
    KPLocalCover.sigmaTwo F ζ hζ v (KPScalarSplitCentral.scalarMatrix F v y)
      (KubotaRankTwo.d K y⁻¹ 1 * KubotaRankTwo.w K) = 1 := by
  have hx : KubotaRankTwo.X K (KPScalarSplitCentral.scalarMatrix F v y) = y := by
    apply Units.ext
    simp [KubotaRankTwo.X, KubotaRankTwo.x, KPScalarSplitCentral.scalarMatrix,
      Matrix.scalar, Matrix.diagonal_apply]
  have hb : KPHilbert.B3 F ζ hζ v (y ^ 2) y⁻¹ = 1 := by
    rw [KubotaDefectSymbolAlgebra.inv_right _ _ _ (KPHilbert.B3_laws F ζ hζ v).2.1]
    simp only [pow_two, (KPHilbert.B3_laws F ζ hζ v).1,
      (KPHilbert.B3_laws F ζ hζ v).2.2.2.2.2, one_mul, inv_one]
  simp [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, X_dw,
    ← w_d F q y, X_wd, hx, B1, B2, hb]
private lemma raw_w_A (y : Kˣ) :
    KPStandardLocalRootLifts.signedW F ζ hζ v * KPStandardLocalRootLifts.A F ζ hζ v y =
      KPScalarSplitCentral.scalarHom F ζ hζ v y *
        (KPStandardLocalRootLifts.A F ζ hζ v y⁻¹ * KPStandardLocalRootLifts.signedW F ζ hζ v) := by
  rw [KPStandardLocalRootLifts.signedW, KPStandardLocalRootLifts.A,
    KPStandardLocalRootLifts.A, KPLocalCover.sectionMap_mul, sigma_wd,
    map_one, one_mul, KPLocalCover.sectionMap_mul, sigma_dw, map_one, one_mul]
  change _ = KPLocalCover.sectionMap F ζ hζ v
    (KPScalarSplitCentral.scalarMatrix F v y) * _
  rw [KPLocalCover.sectionMap_mul, sigma_scalar_dw, map_one, one_mul, w_d F q y]

private theorem signedW_conjugates_A (y : Kˣ) :
    (KPPGLLocalCover.signedW F ζ hζ v)⁻¹ * KPPGLLocalCover.A F ζ hζ v y *
      KPPGLLocalCover.signedW F ζ hζ v = KPPGLLocalCover.A F ζ hζ v y⁻¹ := by
  have he := congrArg (KPPGLLocalCover.coverQuotient F ζ hζ v) (raw_w_A F ζ hζ q y)
  have hs : KPPGLLocalCover.coverQuotient F ζ hζ v
      (KPScalarSplitCentral.scalarHom F ζ hζ v y) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩
  simp only [map_mul, hs, one_mul] at he
  change KPPGLLocalCover.signedW F ζ hζ v * KPPGLLocalCover.A F ζ hζ v y =
    KPPGLLocalCover.A F ζ hζ v y⁻¹ * KPPGLLocalCover.signedW F ζ hζ v at he
  have hw : (KPPGLLocalCover.signedW F ζ hζ v)⁻¹ = KPPGLLocalCover.signedW F ζ hζ v := by
    apply inv_eq_of_mul_eq_one_left
    exact (pow_two _).symm.trans (KPPGLLocalCover.signedW_sq F ζ hζ v)
  rw [hw, he, mul_assoc]
  simpa [← pow_two, KPPGLLocalCover.signedW_sq] using
    congrArg (fun w => KPPGLLocalCover.A F ζ hζ v y⁻¹ * w)
      (KPPGLLocalCover.signedW_sq F ζ hζ v)

end WeylAux

variable {H D : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup D] [Finite D] [DecidableEq D]
variable (T : LocalHeisenbergData H D)
variable (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
variable (P : Polarization T) (B : Binding F ζ hζ q A P)
local instance : (KPPGLLocalCover.scalarSubgroup F (Sum.inr q)).Normal :=
  KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
private lemma torus_inj {x y : H} (h : (A.torus x : Cover F ζ hζ q) = A.torus y) : x = y :=
  A.torus_injective (Subtype.ext h)
include P B in
private lemma proj_eq (g : Cover F ζ hζ q) : A.projection g = KPLocalSmoothRepresentation.projection F ζ hζ q g := by
  induction g using QuotientGroup.induction_on with | _ g =>
    exact B.projection_eq g
private lemma pgl_inj : Function.Injective (KPLocalSmoothRepresentation.ordinaryPGLMap F q) := by
  letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
  intro a b
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      intro h
      change Matrix.ProjGenLinGroup.mk a = Matrix.ProjGenLinGroup.mk b at h
      obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
      apply (QuotientGroup.mk'_eq_mk' _).mpr
      exact ⟨KPScalarSplitCentral.scalarMatrix F (Sum.inr q) u, ⟨u, rfl⟩, hu⟩
include P B in
private lemma fiber (x y : Cover F ζ hζ q) (he : A.projection x = A.projection y) :
    ∃ e, x = KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e * y := by
  have hp : KPPGLLocalCover.projection F ζ hζ (Sum.inr q) (x * y⁻¹) = 1 := by
    apply pgl_inj F q
    change KPLocalSmoothRepresentation.projection F ζ hζ q (x * y⁻¹) =
      KPLocalSmoothRepresentation.ordinaryPGLMap F q 1
    rw [← proj_eq F ζ hζ q T A P B, map_mul, map_inv, he, mul_inv_cancel, map_one]
  have hm : x * y⁻¹ ∈ (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q)).range := by
    rw [KPPGLLocalCover.range_centralInjection_eq_ker_projection]
    exact hp
  obtain ⟨e, he⟩ := hm
  exact ⟨e, (eq_mul_inv_iff_mul_eq.mp he).symm⟩
private lemma weyl_root (y : (LocalField F q)ˣ) :
    A.weyl (B.rootTorus y) = B.rootTorus y⁻¹ := by
  apply torus_inj F ζ hζ q T A
  rw [A.weyl_from_lift, B.weyl_eq, B.torus_eq, B.torus_eq]
  change (signedWeyl F ζ hζ q)⁻¹ * KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y ^ 2) *
    signedWeyl F ζ hζ q = KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y⁻¹ ^ 2)
  have hw : signedWeyl F ζ hζ q = KPPGLLocalCover.signedW F ζ hζ (Sum.inr q) := by
    unfold signedWeyl
    rw [signedWeyl_eq_prescribed_signed]
    rfl
  rw [hw, WeylAux.signedW_conjugates_A]
  simp
include P B in
private lemma cube_sheet (y : (LocalField F q)ˣ) :
    (A.torus (A.cubeLift y : H) : Cover F ζ hζ q) = KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y ^ 3) := by
  let c := (A.torus (A.cubeLift y : H) : Cover F ζ hζ q)
  let d := KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y ^ 3)
  have hp : A.projection c = A.projection d := by
    rw [A.torus_projection, A.cube_coordinate]
    change _ = A.projection (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (y ^ 3)))
    rw [B.projection_eq]
    rfl
  obtain ⟨e, he⟩ := fiber F ζ hζ q T A P B c d hp
  have hi : d⁻¹ = KPPGLLocalCover.A F ζ hζ (Sum.inr q) (y⁻¹ ^ 3) := by
    apply inv_eq_of_mul_eq_one_right
    rw [KPPGLLocalCover.A_mul]
    have hB : KPHilbert.B3 F ζ hζ (Sum.inr q) (y ^ 3) (y⁻¹ ^ 3) = 1 := by
      rw [pow_succ, pow_succ, (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1,
        (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1]
      simp only [pow_one]
      rw [← pow_two, ← pow_succ]
      exact Subtype.ext (KPHilbert.B3 F ζ hζ (Sum.inr q) y (y⁻¹ ^ 3)).property
    simp only [hB, one_pow, map_one, one_mul]
    rw [← mul_pow, mul_inv_cancel, one_pow]
    change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) 1) = 1
    rw [KPStandardLocalRootLifts.A_one, map_one]
  have hw : A.liftedW = KPPGLLocalCover.signedW F ζ hζ (Sum.inr q) := by
    rw [B.weyl_eq]
    unfold signedWeyl
    rw [signedWeyl_eq_prescribed_signed]
    rfl
  have hc : A.liftedW⁻¹ * c * A.liftedW = c⁻¹ := by
    rw [← A.weyl_from_lift, ← A.weylCenter_coe, A.weyl_cube, map_inv,
      Subgroup.coe_inv, map_inv]
    rfl
  have hd : A.liftedW⁻¹ * d * A.liftedW = d⁻¹ := by
    rw [hw, WeylAux.signedW_conjugates_A, hi]
    simp
  let z := KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e
  have hz := Subgroup.mem_center_iff.mp
    (KPPGLLocalCover.centralInjection_range_le_center F ζ hζ (Sum.inr q) ⟨e, rfl⟩)
  have he2 : z = z⁻¹ := by
    rw [he] at hc
    change A.liftedW⁻¹ * (z * d) * A.liftedW = (z * d)⁻¹ at hc
    rw [← mul_assoc, hz A.liftedW⁻¹, mul_assoc z, mul_assoc z, hd,
      mul_inv_rev, ← hz d⁻¹] at hc
    exact mul_left_cancel hc
  have h2 : e ^ 2 = 1 := by
    apply KPPGLLocalCover.centralInjection_injective F ζ hζ (Sum.inr q)
    rw [map_pow, map_one]
    change z ^ 2 = 1
    rw [pow_two]
    conv_lhs => lhs; rw [he2]
    exact inv_mul_cancel _
  have h3 : e ^ 3 = 1 := Subtype.ext e.property
  have he1 : e = 1 := by
    simpa [pow_succ, h2] using h3
  simpa [he1] using he
private lemma BcubeL (x y : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) (x ^ 3) y = 1 := by
  rw [pow_succ, pow_succ, (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1,
    (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1]
  simp only [pow_one]
  rw [← pow_two, ← pow_succ]
  exact Subtype.ext (KPHilbert.B3 F ζ hζ (Sum.inr q) x y).property
private lemma Bself (x : (LocalField F q)ˣ) : KPHilbert.B3 F ζ hζ (Sum.inr q) x⁻¹ x = 1 := by
  rw [KubotaDefectSymbolAlgebra.inv_left _ _ _ (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1]
  rw [(KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 x |>.1, inv_one]
private lemma Bdiag (a u v : (LocalField F q)ˣ) :
    KPHilbert.B3 F ζ hζ (Sum.inr q) (((-a) * v ^ 3)⁻¹ ^ 2) ((a * u ^ 3) ^ 2) = 1 := by
  have hn : ((-a) * v ^ 3)⁻¹ ^ 2 = a⁻¹ ^ 2 * (v⁻¹ ^ 2) ^ 3 := by
    simp only [mul_inv_rev, mul_pow, inv_pow, Even.neg_pow (show Even 2 from by decide)]
    rw [← pow_mul, ← pow_mul]
    ac_rfl
  have hp : (a * u ^ 3) ^ 2 = a ^ 2 * (u ^ 2) ^ 3 := by simp [mul_pow, ← pow_mul]
  rw [hn, hp, (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1, BcubeL, mul_one,
    (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1]
  have hR : KPHilbert.B3 F ζ hζ (Sum.inr q) (a⁻¹ ^ 2) ((u ^ 2) ^ 3) = 1 := by
    rw [(KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.1, BcubeL, inv_one]
  rw [hR, mul_one, inv_pow, Bself]
private lemma diagonal_word (a u v : (LocalField F q)ˣ) :
    A.weyl (B.rootTorus ((-a) * v ^ 3)) * B.rootTorus (a * u ^ 3) =
      (A.cubeLift ((u / v) ^ 2) : H) := by
  apply torus_inj F ζ hζ q T A
  simp only [map_mul, Subgroup.coe_mul]
  rw [weyl_root F ζ hζ q T A P B, B.torus_eq, B.torus_eq, cube_sheet F ζ hζ q T A P B]
  rw [hLift, hLift, KPPGLLocalCover.A_mul, Bdiag, one_pow, map_one, one_mul]
  congr 1
  simp only [mul_pow, inv_pow, Even.neg_pow (show Even 2 from by decide), div_pow, div_eq_mul_inv]
  simp only [← pow_mul]
  group
  ac_rfl
private lemma center_diagonal (a u v : (LocalField F q)ˣ) (V : CenterModule T) (h : H) :
    ((centerTorus F ζ hζ q T A .minus (B.rootTorus ((-a) * v ^ 3)))
      ((centerTorus F ζ hζ q T A .plus (B.rootTorus (a * u ^ 3))) V)).val h =
      normPower (LocalField F q) (((u / v) ^ 2) ^ 3) (1 / 6) * V.val h := by
  change V.val (h * A.weyl (B.rootTorus ((-a) * v ^ 3)) * B.rootTorus (a * u ^ 3)) = _
  rw [mul_assoc, diagonal_word F ζ hζ q T A P B]
  have hc := Subgroup.mem_center_iff.mp (T.central (A.cubeLift ((u / v) ^ 2)).property) h
  rw [hc, V.property]
  change (T.ω (A.cubeLift _) : ℂ) * _ = _
  rw [A.exceptional_cube]

private lemma norm_mul (x y : (LocalField F q)ˣ) (z : ℂ) :
    normPower (LocalField F q) (x * y) z =
      normPower (LocalField F q) x z * normPower (LocalField F q) y z := by
  rw [normPower, localAbs_mul, Real.log_mul (ne_of_gt (localAbs_pos _ x))
    (ne_of_gt (localAbs_pos _ y)), Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl
private lemma norm_neg (x : (LocalField F q)ˣ) (z : ℂ) :
    normPower (LocalField F q) (-x) z = normPower (LocalField F q) x z := by
  simp [normPower, localAbs, Valuation.map_neg]
private lemma norm_pow (x : (LocalField F q)ˣ) (n : ℕ) (z : ℂ) :
    normPower (LocalField F q) (x ^ n) z = normPower (LocalField F q) x (n * z) := by
  have ha : localAbs (LocalField F q) (x ^ n) = localAbs (LocalField F q) x ^ n := by
    induction n with
    | zero => simp [localAbs_one]
    | succ n ih => rw [pow_succ, localAbs_mul, ih, pow_succ]
  simp only [normPower, ha, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring
private lemma norm_inv (x : (LocalField F q)ˣ) (z : ℂ) :
    normPower (LocalField F q) x⁻¹ z = (normPower (LocalField F q) x z)⁻¹ := by
  have ha : localAbs (LocalField F q) x⁻¹ = (localAbs (LocalField F q) x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← localAbs_mul, inv_mul_cancel, localAbs_one]
  simp [normPower, ha, Real.log_inv, Complex.exp_neg, mul_neg]
private lemma norm_add (x : (LocalField F q)ˣ) (z w : ℂ) :
    normPower (LocalField F q) x (z + w) = normPower (LocalField F q) x z * normPower (LocalField F q) x w := by
  simp [normPower, add_mul, Complex.exp_add]
private lemma norm_unram (r t₀ : ℂˣ)
    (ht₀ : (t₀ : ℂ) = KPRankOneReverseRegulatorShells.t F q (r : ℂ)) (x : (LocalField F q)ˣ) :
    normPower (LocalField F q) x (1 + 6 * KPRankOneReverseRegulatorShells.additiveParameter F q r) =
      KPCubicExpansion.omega (LocalField F q) t₀ x := by
  let z := KPRankOneReverseRegulatorShells.additiveParameter F q r
  let L : ℂ := Real.log (residueCardinality (LocalField F q) : ℝ)
  have hq : 0 < (residueCardinality (LocalField F q) : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField (ValuativeRel.valuation (LocalField F q)).integer))
  have hl : (Real.log (localAbs (LocalField F q) x) : ℂ) =
      -(KPCubicExpansion.valuationExponent (LocalField F q) x : ℂ) * L := by
    simp only [localAbs, KPCubicExpansion.valuationExponent]
    rw [Real.log_rpow hq]
    rw [Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_neg, neg_neg]
  have ht : Complex.exp (-(1 + 6 * z) * L) = (t₀ : ℂ) := by
    rw [show -(1 + 6 * z) * L = -L + 6 * (-z * L) by ring,
      Complex.exp_add]
    rw [show (6 : ℂ) = ((6 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul]
    have hr := KPRankOneReverseRegulatorShells.root_parameter_additiveParameter F q r
    change Complex.exp (-z * L) = (r : ℂ) at hr
    rw [hr, ht₀, KPRankOneReverseRegulatorShells.t]
    congr 1
    rw [Complex.exp_neg]
    congr 1
    exact (Complex.ofReal_exp (Real.log (residueCardinality (LocalField F q) : ℝ))).symm |>.trans
      (congrArg Complex.ofReal (Real.exp_log hq))
  rw [normPower, hl]
  change Complex.exp ((1 + 6 * z) * (-(KPCubicExpansion.valuationExponent (LocalField F q) x : ℂ) * L)) = _
  rw [show (1 + 6 * z) * (-(KPCubicExpansion.valuationExponent (LocalField F q) x : ℂ) * L) =
    (KPCubicExpansion.valuationExponent (LocalField F q) x : ℂ) * (-(1 + 6 * z) * L) by ring,
    Complex.exp_int_mul, ht]
  simp [KPCubicExpansion.omega]

theorem diagonal_center_action (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
    {H D : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CommGroup D] [Finite D] [DecidableEq D]
    (T : LocalHeisenbergData H D)
    (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
    (P : Polarization T) (B : Binding F ζ hζ q A P)
    (hcentral : ∀ e : rootsOfUnity 3 F, B.centralTorus e ∈ T.C)
    (hcharacter : ∀ e : rootsOfUnity 3 F,
      T.ω ⟨B.centralTorus e, hcentral e⟩ = B.eta e)
    (r t₀ : ℂˣ)
    (ht₀ : (t₀ : ℂ) = KPRankOneReverseRegulatorShells.t F q (r : ℂ))
    (a u v : (LocalField F q)ˣ) (V : CenterModule T) (h : H) :
    (B.eta (kappa F ζ hζ q ((-a) * v ^ 3) 0) : ℂ) *
      (B.eta (kappa F ζ hζ q (a * u ^ 3) (((-a) * v ^ 3 : (LocalField F q)ˣ) : LocalField F q)) : ℂ) *
      normPower (LocalField F q) (((-a) * v ^ 3) ^ 2)
        (-KPRankOneReverseRegulatorShells.additiveParameter F q r) *
      normPower (LocalField F q) ((a * u ^ 3) ^ 2)
        (KPRankOneReverseRegulatorShells.additiveParameter F q r) *
      ((centerTorus F ζ hζ q T A .minus (B.rootTorus ((-a) * v ^ 3)))
        ((centerTorus F ζ hζ q T A .plus (B.rootTorus (a * u ^ 3))) V)).val h =
      KPCubicExpansion.omega (LocalField F q) t₀ u *
        (KPCubicExpansion.omega (LocalField F q) t₀ v)⁻¹ * V.val h := by
  rw [kappa_eq_one, kappa_eq_one]
  simp only [map_one, Units.val_one, one_mul]
  rw [center_diagonal F ζ hζ q T A P B]
  let z := KPRankOneReverseRegulatorShells.additiveParameter F q r
  have hn (x : (LocalField F q)ˣ) : normPower (LocalField F q) x (-z) =
      (normPower (LocalField F q) x z)⁻¹ := by
    simp [normPower, neg_mul, Complex.exp_neg]
  have hnon (x : (LocalField F q)ˣ) : normPower (LocalField F q) x z ≠ 0 := Complex.exp_ne_zero _
  have hs : normPower (LocalField F q) (((-a) * v ^ 3) ^ 2) (-z) *
      normPower (LocalField F q) ((a * u ^ 3) ^ 2) z *
      normPower (LocalField F q) (((u / v) ^ 2) ^ 3) (1 / 6) =
        KPCubicExpansion.omega (LocalField F q) t₀ u *
          (KPCubicExpansion.omega (LocalField F q) t₀ v)⁻¹ := by
    simp only [norm_pow, norm_mul, norm_neg, div_eq_mul_inv, norm_inv]
    have h6 : (2 : ℂ) * ((3 : ℂ) * (1 / 6)) = 1 := by norm_num
    norm_num only [Nat.cast_ofNat, one_mul] at *
    have h2 : (2 : ℂ) * -z = -(2 * z) := by ring
    rw [h2]
    have hneg (x : (LocalField F q)ˣ) (w : ℂ) : normPower (LocalField F q) x (-w) =
        (normPower (LocalField F q) x w)⁻¹ := by simp [normPower, neg_mul, Complex.exp_neg]
    rw [hneg, mul_neg, hneg]
    have h6z : (3 : ℂ) * (2 * z) = 6 * z := by ring
    rw [h6z]
    rw [← norm_unram F q r t₀ ht₀ u, ← norm_unram F q r t₀ ht₀ v,
      norm_add, norm_add]
    have ha : normPower (LocalField F q) a (2 * z) ≠ 0 := Complex.exp_ne_zero _
    have hv : normPower (LocalField F q) v (6 * z) ≠ 0 := Complex.exp_ne_zero _
    have hv1 : normPower (LocalField F q) v 1 ≠ 0 := Complex.exp_ne_zero _
    dsimp [z] at *
    field_simp
    <;> ring
  calc
    _ = (normPower (LocalField F q) (((-a) * v ^ 3) ^ 2) (-z) *
        normPower (LocalField F q) ((a * u ^ 3) ^ 2) z *
        normPower (LocalField F q) (((u / v) ^ 2) ^ 3) (1 / 6)) * V.val h := by ring
    _ = _ := by rw [hs]

end
end DedekindZetaZeroFree.KPRankOneLiftedDiagonal

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.CubeCosetDiagonalRegulator
section







section

namespace DedekindZetaZeroFree.KPRankOneLiftedRegulatedDiagonalAlgebra

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
variable {H D : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup D] [Finite D] [DecidableEq D]
variable (T : LocalHeisenbergData H D)
variable (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
variable (P : Polarization T)

def sourceTranslation (a b u v : (LocalField F q)ˣ) : LocalField F q :=
  (a : LocalField F q) * (u : LocalField F q) ^ 3 +
    (b : LocalField F q) * (v : LocalField F q) ^ 3

def reverseIncrement (b v : (LocalField F q)ˣ) : (LocalField F q)ˣ := b * v ^ 3

def doubleKernel (B : Binding F ζ hζ q A P)
    (rep : D → H) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (z lam : ℂ) (h : H)
    (a b u v : (LocalField F q)ˣ) : ℂ :=
  let ξ := a * u ^ 3
  let η := reverseIncrement F q b v
  (B.eta (kappa F ζ hζ q η 0) : ℂ) *
    (B.eta (kappa F ζ hζ q ξ (η : LocalField F q)) : ℂ) *
    normPower (LocalField F q) (η ^ 2) (-z) *
    normPower (LocalField F q) (ξ ^ 2) z *
    ((centerTorus F ζ hζ q T A .minus (B.rootTorus η))
      ((centerTorus F ζ hζ q T A .plus (B.rootTorus ξ))
        ((centerCoordinates T rep hrep).symm
          (φ (sourceTranslation F q a b u v) • Pi.single d (1 : ℂ))))).val h *
    normPower (LocalField F q) η lam

end

end DedekindZetaZeroFree.KPRankOneLiftedRegulatedDiagonalAlgebra

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Tame.InverseRootTestIndicators
section







noncomputable section
namespace DedekindZetaZeroFree.TameInverseRootValueAudit

open scoped NumberField Classical
open NumberField IsDedekindDomain ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann
open KPTameJacquetTestDuality KPTameTransposeKernelUnfolding
open _root_.DedekindZetaZeroFree.TameInverseRootValueAudit renaming actual_full_inverse_root_factorization → actual_full_inverse_root_factorization
open _root_.DedekindZetaZeroFree.TameInverseRootValueAudit renaming normalized_centre_torus_value → normalized_centre_torus_value
open _root_.DedekindZetaZeroFree.TameInverseRootValueAudit renaming hilbert_shift_by_cube → hilbert_shift_by_cube

theorem eventual_inverse_root_normalized_test_indicator
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q)
    (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (hnormalized : KPTameTransposeLiteral.RawNormalizedExtension F ζ hζ q S P)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ i : Fin 3,
      ∀ f : scalarSections F ζ hζ q S P hP .minus,
      IsMinusTest F ζ hζ q S P hP
        (diagonalLift F ζ hζ q π (-1, (i.val : ℤ) + 1)) m f →
      ∀ u : (KPTameCompact.O F q)ˣ, ∀ v : LocalField F q,
      f.val (KPRankOneShellContinuation.kernelW (LocalField F q) S.borel .minus *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) v *
        (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q)
            (-(KPTameCompact.unitInclusion F q u : LocalField F q) / π))) =
      (((fun t : LocalField F q =>
          ((π ^ ((i.val : ℤ) + 1) : (LocalField F q)ˣ) : LocalField F q) /
            ((KPTameCompact.unitInclusion F q u : LocalField F q) +
              (π : LocalField F q) * t)) ''
        rootLevelSet F ζ hζ q m).indicator
        (fun _ => (ordinaryIota F ζ hζ
          (KPHilbert.B3 F ζ hζ (Sum.inr q) π (KPTameCompact.unitInclusion F q u) ^
            ((i.val : ℤ) + 1)) : ℂ))) v := by
  obtain ⟨D, hD, hdeep⟩ := KPLocalChartTopology.deep_chart_topology F ζ hζ q
  obtain ⟨R, hR⟩ := eventual_inverse_root_chart_ratio_cube F ζ hζ q S P hP π hπ
  refine ⟨max D R, ?_⟩
  intro m hm i f hf u v
  have hmd : D ≤ m := (le_max_left _ _).trans hm
  have hmr : R ≤ m := (le_max_right _ _).trans hm
  have hdepth : KPLocalChartTopology.MatrixChartDepth F q m := (hdeep m hmd).1
  let chart : LocalField F q → LocalField F q := fun t =>
    ((π ^ ((i.val : ℤ) + 1) : (LocalField F q)ˣ) : LocalField F q) /
      ((KPTameCompact.unitInclusion F q u : LocalField F q) + (π : LocalField F q) * t)
  change _ = ((chart '' rootLevelSet F ζ hζ q m).indicator (fun _ => _)) v
  by_cases hv : v ∈ chart '' rootLevelSet F ζ hζ q m
  · rw [Set.indicator_of_mem hv]
    obtain ⟨t, ht, rfl⟩ := hv
    have htint := ht
    rw [KPTameTransposeUnitNumeratorSteps.rootLevelSet_eq_congruence_ideal
      F q ζ hζ S P m (lt_of_lt_of_le Nat.zero_lt_one hdepth.1)] at htint
    obtain ⟨t₀, ht₀, htval⟩ := htint
    change (t₀ : LocalField F q) = t at htval
    obtain ⟨w, hw⟩ := KPTameTransposeUnitNumeratorSteps.fullDiagonal_shifted_unit F q π hπ u t₀
    have hw' : (KPTameCompact.unitInclusion F q w : LocalField F q) =
        (KPTameCompact.unitInclusion F q u : LocalField F q) + (π : LocalField F q) * t := by
      simpa only [htval] using hw
    have hchart : chart t = ((π ^ ((i.val : ℤ) + 1) /
        KPTameCompact.unitInclusion F q w : (LocalField F q)ˣ) : LocalField F q) := by
      simp only [chart, Units.val_div_eq_div_val, hw']
    rw [hchart, actual_full_inverse_root_factorization F ζ hζ q S π
      (KPTameCompact.unitInclusion F q u) (KPTameCompact.unitInclusion F q w) i t hw']
    obtain ⟨h, hh, hχ⟩ := normalized_centre_torus_value F ζ hζ q S P hP hnormalized π w i
    let x : LocalField F q := -(KPTameCompact.unitInclusion F q w : LocalField F q) /
      ((π ^ ((i.val : ℤ) + 1) : (LocalField F q)ˣ) : LocalField F q)
    let n := S.borel.upperRoot (Multiplicative.ofAdd x)
    have hn : (n : ActualCover F ζ hζ q) = KPPGLLocalCover.N F ζ hζ (Sum.inr q) x :=
      (S.openCell P).upper_eq _
    let b : BL F ζ hζ q S P :=
      ⟨(n * S.borel.torus h : S.borel.B), ⟨n * S.borel.torus h, by
        change S.borel.retract (n * S.borel.torus h) ∈ HL F ζ hζ q S P
        rw [map_mul, S.borel.retract_upperRoot, S.borel.retract_torus, one_mul]
        exact h.property, rfl⟩⟩
    have hb : retractL F ζ hζ q S P b = h := by
      apply Subtype.ext
      change S.borel.retract (inBorel F ζ hζ q S P b) = h
      have hi : inBorel F ζ hζ q S P b = n * S.borel.torus h := Subtype.ext rfl
      rw [hi, map_mul, S.borel.retract_upperRoot, S.borel.retract_torus, one_mul]
    have hcentral : Commute
        (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q)
          (KPHilbert.B3 F ζ hζ (Sum.inr q) π (KPTameCompact.unitInclusion F q w) ^
            ((i.val : ℤ) + 1))) (KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) := by
      have hz := KPPGLLocalCover.centralInjection_range_le_center F ζ hζ (Sum.inr q)
        ⟨KPHilbert.B3 F ζ hζ (Sum.inr q) π (KPTameCompact.unitInclusion F q w) ^
          ((i.val : ℤ) + 1), rfl⟩
      exact ((Subgroup.mem_center_iff.mp hz) _).symm
    have hbval : (b : ActualCover F ζ hζ q) =
        KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q)
          (KPHilbert.B3 F ζ hζ (Sum.inr q) π (KPTameCompact.unitInclusion F q w) ^
            ((i.val : ℤ) + 1)) * KPPGLLocalCover.N F ζ hζ (Sum.inr q) x *
          KPPGLLocalCover.A F ζ hζ (Sum.inr q) ((KPTameCompact.unitInclusion F q w)^2) := by
      change (n : ActualCover F ζ hζ q) * (S.borel.torus h : ActualCover F ζ hζ q) = _
      rw [hn, S.torus_full, hh, ← mul_assoc, hcentral.eq]
    have hfixed : f.val ((diagonalLift F ζ hζ q π (-1, (i.val : ℤ) + 1) *
        KPPGLLocalCover.W F ζ hζ (Sum.inr q)) * KPPGLLocalCover.N F ζ hζ (Sum.inr q) t) = 1 := by
      have he := congrArg (fun g : scalarSections F ζ hζ q S P hP .minus =>
        g.val (diagonalLift F ζ hζ q π (-1, (i.val : ℤ) + 1) *
          KPPGLLocalCover.W F ζ hζ (Sum.inr q))) (hf.1 _ ht)
      change f.val (_ * KPPGLLocalCover.N F ζ hζ (Sum.inr q) t) = _ at he
      exact he.trans hf.2.2
    change f.val (_ * _ * _ * ((diagonalLift F ζ hζ q π (-1, (i.val : ℤ) + 1) *
      KPPGLLocalCover.W F ζ hζ (Sum.inr q)) * KPPGLLocalCover.N F ζ hζ (Sum.inr q) t)) = _
    rw [← hbval, f.property.1, hfixed, mul_one, chi, hb, hχ]
    obtain ⟨y, hy⟩ := hR m hmr u w t ht hw'
    rw [hilbert_shift_by_cube F ζ hζ q π (KPTameCompact.unitInclusion F q u)
      y (KPTameCompact.unitInclusion F q w) hy]
  · rw [Set.indicator_of_notMem hv]
    apply Classical.byContradiction
    intro hnonzero
    have hs := hf.2.1 (show _ ∈ Function.support f.val from hnonzero)
    obtain ⟨t, w, ht, hw, hv'⟩ :=
      KPTameTransposeUnitNumeratorSteps.fullDiagonal_actual_support_inverse_root_chart
        F ζ hζ q S P π hπ i m hdepth u v hs
    apply hv
    refine ⟨t, ht, ?_⟩
    rw [hv', Units.val_div_eq_div_val, hw]

end DedekindZetaZeroFree.TameInverseRootValueAudit

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Tame.InverseRootInnerHaarValues
section







noncomputable section
namespace DedekindZetaZeroFree.TameInverseRootValueAudit

open scoped NumberField Classical
open NumberField IsDedekindDomain ValuativeRel MeasureTheory
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPTameJacquetTestDuality KPTameTransposeKernelUnfolding
open KPTameTransposeUnitNumeratorSteps

theorem eventual_inverse_root_inner_haar_value
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q)
    (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (hnormalized : KPTameTransposeLiteral.RawNormalizedExtension F ζ hζ q S P)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ i : Fin 3,
      ∀ f : scalarSections F ζ hζ q S P hP .minus,
      IsMinusTest F ζ hζ q S P hP
        (diagonalLift F ζ hζ q π (-1, (i.val : ℤ) + 1)) m f →
      ∀ u : (KPTameCompact.O F q)ˣ,
      let g : LocalField F q → ℂ := fun v =>
        f.val (KPRankOneShellContinuation.kernelW (LocalField F q) S.borel .minus *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) v *
          (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
            KPPGLLocalCover.N F ζ hζ (Sum.inr q)
              (-(KPTameCompact.unitInclusion F q u : LocalField F q) / π)))
      let A : Set (LocalField F q) := (fun t : LocalField F q =>
        ((π ^ ((i.val : ℤ) + 1) : (LocalField F q)ˣ) : LocalField F q) /
          ((KPTameCompact.unitInclusion F q u : LocalField F q) +
            (π : LocalField F q) * t)) '' rootLevelSet F ζ hζ q m
      Integrable g μ ∧ (∀ v ∉ A, g v = 0) ∧
        (∫ v : LocalField F q, g v ∂μ) =
          (rootMass F ζ hζ q μ m : ℂ) *
            ((residueCardinality (LocalField F q) : ℂ) ^ (-(i.val : ℤ) - 2)) *
              (ordinaryIota F ζ hζ
                (KPHilbert.B3 F ζ hζ (Sum.inr q) π (KPTameCompact.unitInclusion F q u) ^
                  ((i.val : ℤ) + 1)) : ℂ) := by
  obtain ⟨M, hM⟩ := eventual_inverse_root_normalized_test_indicator
    F ζ hζ q S P hP htame hnormalized π hπ
  refine ⟨max M 1, ?_⟩
  intro m hm i f hf u
  have hmM : M ≤ m := (le_max_left _ _).trans hm
  have hmpos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hm)
  dsimp only
  let A : Set (LocalField F q) := (fun t : LocalField F q =>
    ((π ^ ((i.val : ℤ) + 1) : (LocalField F q)ˣ) : LocalField F q) /
      ((KPTameCompact.unitInclusion F q u : LocalField F q) +
        (π : LocalField F q) * t)) '' rootLevelSet F ζ hζ q m
  let e : ℂ := ordinaryIota F ζ hζ
    (KPHilbert.B3 F ζ hζ (Sum.inr q) π (KPTameCompact.unitInclusion F q u) ^
      ((i.val : ℤ) + 1))
  have hg : (fun v : LocalField F q =>
      f.val (KPRankOneShellContinuation.kernelW (LocalField F q) S.borel .minus *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) v *
        (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q)
            (-(KPTameCompact.unitInclusion F q u : LocalField F q) / π)))) =
      A.indicator (fun _ => e) := funext (hM m hmM i f hf u)
  rw [hg]
  have hrootmeas : MeasurableSet (rootLevelSet F ζ hζ q m) :=
    (rootLevelSet_isOpen F ζ hζ q S P m hmpos).measurableSet
  have hA : A = (fun t : LocalField F q =>
      ((π ^ ((i.val : ℤ) + 1) / KPTameCompact.unitInclusion F q u :
        (LocalField F q)ˣ) : LocalField F q) -
      ((π ^ ((i.val : ℤ) + 2) / (KPTameCompact.unitInclusion F q u)^2 :
        (LocalField F q)ˣ) : LocalField F q) * t) '' rootLevelSet F ζ hζ q m := by
    dsimp [A]
    rw [rootLevelSet_eq_congruence_ideal F q ζ hζ S P m hmpos,
      fullDiagonal_inverse_root_ideal_image F q π hπ u i]
  let a : LocalField F q := ((π ^ ((i.val : ℤ) + 1) /
    KPTameCompact.unitInclusion F q u : (LocalField F q)ˣ) : LocalField F q)
  let c : (LocalField F q)ˣ := π ^ ((i.val : ℤ) + 2) /
    (KPTameCompact.unitInclusion F q u)^2
  let E := (MeasurableEquiv.mulLeft₀ (-(c : LocalField F q))
    (neg_ne_zero.mpr c.ne_zero)).trans (MeasurableEquiv.addLeft a)
  have hmeas : MeasurableSet A := by
    rw [hA]
    change MeasurableSet ((fun t => a - (c : LocalField F q) * t) '' _)
    have he : (fun t => a - (c : LocalField F q) * t) = E := by
      funext t
      simp [E, sub_eq_add_neg]
    rw [he]
    exact E.measurableSet_image.mpr hrootmeas
  have hI : IsCompact ((valuation (LocalField F q)).integer : Set (LocalField F q)) := by
    have hr := isCompact_range (continuous_subtype_val :
      Continuous (fun x : ↥(valuation (LocalField F q)).integer => (x : LocalField F q)))
    convert hr using 1
    ext x
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩
  have hrootfin : μ (rootLevelSet F ζ hζ q m) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (b := μ ((valuation (LocalField F q)).integer : Set (LocalField F q)))
    · apply measure_mono
      rw [rootLevelSet_eq_congruence_ideal F q ζ hζ S P m hmpos]
      rintro _ ⟨t, _, rfl⟩
      exact t.property
    · exact hI.measure_lt_top
  have hAfin : μ A ≠ ⊤ := by
    change μ ((fun t : LocalField F q => _) '' rootLevelSet F ζ hζ q m) ≠ ⊤
    rw [fullDiagonal_inverse_root_haar_mass F q ζ hζ S P μ π hπ u i m hmpos]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrootfin
  refine ⟨(integrable_indicator_iff hmeas).mpr (integrableOn_const hAfin), ?_, ?_⟩
  · intro v hv
    rw [hM m hmM i f hf u v, Set.indicator_of_notMem hv]
  · rw [integral_indicator_const e hmeas]
    have hmass := fullDiagonal_inverse_root_real_mass F q ζ hζ S P μ π hπ u i m hmpos
    change (μ A).toReal = _ at hmass
    rw [show μ.real A = (μ A).toReal from rfl, hmass]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_natCast]
    ring

end DedekindZetaZeroFree.TameInverseRootValueAudit

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Tame.InverseRootEndpointValues
section






noncomputable section
namespace DedekindZetaZeroFree.TameInverseRootValueAudit
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneShellRepair KPRankOneRootParameter
open KPTameJacquetTestDuality KPTameTransposeKernelUnfolding
open KPTameTransposeUnitNumeratorSteps
open _root_.DedekindZetaZeroFree.TameInverseRootValueAudit renaming eventual_inverse_root_inner_haar_value → eventual_inverse_root_inner_haar_value

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

 def reverseIntegrand (φ : compactPicture S.borel P S.iwasawa .minus)
    (g : ActualCover F ζ hζ q) (s : ℂ) (v : LocalField F q) : ℂ :=
  ((compactTrivialization S.borel P S.iwasawa .minus (-s) φ).val
    (kernelW (LocalField F q) S.borel .minus *
      (S.borel.upperRoot (Multiplicative.ofAdd v) : ActualCover F ζ hζ q) * g)).val 1

private theorem compact_reverse_endpoint
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (φ : compactLevel S.borel P S.iwasawa .minus J)
    (g : ActualCover F ζ hζ q)
    (C : Set (LocalField F q)) (hC : IsCompact C) (hmC : MeasurableSet C)
    (hsupp : ∀ s v, v ∉ C → reverseIntegrand F ζ hζ q S P φ.val g s v = 0) :
    (∀ s, Integrable (reverseIntegrand F ζ hζ q S P φ.val g s) μ) ∧
    ((actualCanonicalReverseMap F ζ hζ q S P μ hμ
      (compactTrivialization S.borel P S.iwasawa .minus 0 φ.val)).val g).val 1 =
        ∫ v, reverseIntegrand F ζ hζ q S P φ.val g 0 v ∂μ := by
  have hsupport (s : ℂ) : Function.support (reverseIntegrand F ζ hζ q S P φ.val g s) ⊆ C := by
    intro v hv
    by_contra h
    exact hv (hsupp s v h)
  have hint (s : ℂ) : Integrable (reverseIntegrand F ζ hζ q S P φ.val g s) μ := by
    apply (integrableOn_iff_integrable_of_support_subset (hsupport s)).mp
    exact standardIntegral_integrableOn_compact (LocalField F q) S.borel P S.iwasawa μ
      .minus s φ.val g 1 C hC hmC
  have hcut (s : ℂ) : (∫ v, reverseIntegrand F ζ hζ q S P φ.val g s v ∂μ) =
      ∫ v in C, reverseIntegrand F ζ hζ q S P φ.val g s v ∂μ := by
    rw [← integral_indicator hmC]
    apply integral_congr_ae
    filter_upwards [] with v
    by_cases hv : v ∈ C
    · rw [Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem hv, hsupp s v hv]
  obtain ⟨l, hl⟩ := actual_initial_cutoff_laurent F ζ hζ q S P μ .minus φ.val g 1 C hC hmC
  let L : ℂ → ℂ := fun s => l.sum (fun n c => (evaluationUnit (LocalField F q) .minus s : ℂ)^n * c)
  have hL (s : ℂ) : (∫ v, reverseIntegrand F ζ hζ q S P φ.val g s v ∂μ) = L s :=
    (hcut s).trans (hl s)
  let p := actualCanonicalLevelNumerator F ζ hζ q S P J hJ μ hμ .minus
  let N : ℂ → ℂ := fun s => ∑ n ∈ p.support,
    (evaluationUnit (LocalField F q) .minus s : ℂ)^n *
      ((compactTrivialization S.borel P S.iwasawa .plus s
        (((p n) φ).val : compactPicture S.borel P S.iwasawa .plus)).val g).val 1
  let V : ℂ → ℂ := fun s =>
    ((compactTrivialization S.borel P S.iwasawa .plus s
      (actualCanonicalContinued F q ζ hζ S P μ hμ .minus s φ.val)).val g).val 1
  have hV (s : ℂ) : V s = (denominator (LocalField F q) .minus s)⁻¹ * N s := by
    dsimp [V]
    rw [actualCanonicalContinued_eq_level F q ζ hζ S P μ hμ .minus s J hJ φ]
    have hv : ((continuedLevel (LocalField F q) S.borel P S.iwasawa J .minus p s φ).val :
        compactPicture S.borel P S.iwasawa .plus) =
        (denominator (LocalField F q) .minus s)⁻¹ •
          ∑ n ∈ p.support, (evaluationUnit (LocalField F q) .minus s : ℂ)^n •
            (((p n) φ).val : compactPicture S.borel P S.iwasawa .plus) := by
      simp only [continuedLevel, evaluate, Finsupp.sum, LinearMap.smul_apply,
        LinearMap.sum_apply, Submodule.coe_smul, Submodule.coe_sum]
    rw [hv]
    change (((compactTrivialization S.borel P S.iwasawa .plus s).toLinearMap _).val g).val 1 = _
    simp only [map_smul, map_sum, Submodule.coe_smul, Submodule.coe_sum,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have hchamber (s : ℂ) (hs : convergenceHalfPlane .minus s) : V s = L s := by
    have he := actualContinued_section_eq_integral F ζ hζ q S P μ hμ
      (actualFamilyUniformizer F q) (actualFamilyUniformizer_spec F q) .minus s hs
      (compactTrivialization S.borel P S.iwasawa .minus (-s) φ.val) g 1
    have he' : V s = ∫ v, reverseIntegrand F ζ hζ q S P φ.val g s v ∂μ := by
      change ((compactTrivialization S.borel P S.iwasawa .plus (- -s)
        (actualContinued F ζ hζ q S P μ hμ (actualFamilyUniformizer F q)
          (actualFamilyUniformizer_spec F q) .minus s
          ((compactTrivialization S.borel P S.iwasawa .minus (-s)).symm
            (compactTrivialization S.borel P S.iwasawa .minus (-s) φ.val)))).val g).val 1 = _ at he
      rw [LinearEquiv.symm_apply_apply, neg_neg] at he
      exact he
    exact he'.trans (hL s)
  have hunit : Differentiable ℂ (fun s => (evaluationUnit (LocalField F q) .minus s : ℂ)) := by
    change Differentiable ℂ (fun s => (r (LocalField F q) s)⁻¹)
    apply Differentiable.inv
    · unfold r
      fun_prop
    · intro s
      exact Complex.exp_ne_zero _
  have hN : Differentiable ℂ N := by
    apply Differentiable.fun_sum
    intro n hn
    apply Differentiable.mul
    · exact hunit.zpow (Or.inl (fun s => Units.ne_zero _))
    · have hh := compact_level_holomorphic S.borel P S.iwasawa .plus J hJ ((p n) φ) 1 g 1
      simpa only [map_one, Module.End.one_apply] using hh
  have hLd : Differentiable ℂ L := by
    apply Differentiable.fun_sum
    intro n hn
    exact (hunit.zpow (Or.inl (fun s => Units.ne_zero _))).mul_const _
  have hden : Differentiable ℂ (denominator (LocalField F q) .minus) := by
    change Differentiable ℂ (fun s => 1 - (residueCardinality (LocalField F q) : ℂ) *
      (r (LocalField F q) s)⁻¹ ^ 6)
    have hpow : Differentiable ℂ (fun s => (r (LocalField F q) s)⁻¹ ^ 6) :=
      hunit.pow 6
    exact Differentiable.sub (differentiable_const (1 : ℂ))
      (Differentiable.mul (differentiable_const (residueCardinality (LocalField F q) : ℂ)) hpow)
  have hEq : N = fun s => denominator (LocalField F q) .minus s * L s := by
    apply AnalyticOnNhd.eq_of_eventuallyEq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hN)
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr (hden.mul hLd)) (z₀ := (-1 : ℂ))
    have ho : IsOpen {s : ℂ | convergenceHalfPlane .minus s} :=
      isOpen_lt Complex.continuous_re continuous_const
    have hm : (-1 : ℂ) ∈ {s : ℂ | convergenceHalfPlane .minus s} := by
      norm_num [convergenceHalfPlane]
    filter_upwards [ho.mem_nhds hm] with s hs
    have hd := denominator_ne_zero_of_convergence (LocalField F q) .minus s hs
    have hh := hchamber s hs
    rw [hV] at hh
    calc
      N s = denominator (LocalField F q) .minus s *
          ((denominator (LocalField F q) .minus s)⁻¹ * N s) := by
        rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      _ = _ := congrArg (denominator (LocalField F q) .minus s * ·) hh
  refine ⟨hint, ?_⟩
  rw [actualCanonicalReverseMap_level F ζ hζ q S P μ hμ J hJ φ]
  have he0 := hV (0 : ℂ)
  dsimp [V] at he0
  rw [actualCanonicalContinued_eq_level F q ζ hζ S P μ hμ .minus 0 J hJ φ] at he0
  rw [he0]
  rw [congrFun hEq 0, ← mul_assoc,
    inv_mul_cancel₀ (denominator_ne_zero_at_zero (LocalField F q) .minus), one_mul, ← hL]

theorem eventual_actual_inverse_root_endpoint
    (hP : IsTamePolarization F ζ hζ q S P)
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (hnormalized : KPTameTransposeLiteral.RawNormalizedExtension F ζ hζ q S P)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ i : Fin 3,
      ∀ f : scalarSections F ζ hζ q S P hP .minus,
      IsMinusTest F ζ hζ q S P hP
        (diagonalLift F ζ hζ q π (-1, (i.val : ℤ) + 1)) m f →
      ∀ u : (KPTameCompact.O F q)ˣ,
      let g := eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q)
          (-(KPTameCompact.unitInclusion F q u : LocalField F q) / π)
      let f₀ := (scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm f
      let φ₀ := (compactTrivialization S.borel P S.iwasawa .minus 0).symm f₀
      (∃ C : Set (LocalField F q), IsCompact C ∧ MeasurableSet C ∧
        ∀ s : ℂ, Integrable (reverseIntegrand F ζ hζ q S P φ₀ g s) μ ∧
          (∀ v ∉ C, reverseIntegrand F ζ hζ q S P φ₀ g s v = 0)) ∧
      ((actualCanonicalReverseMap F ζ hζ q S P μ hμ f₀).val g).val 1 =
        (rootMass F ζ hζ q μ m : ℂ) *
          ((residueCardinality (LocalField F q) : ℂ) ^ (-(i.val : ℤ) - 2)) *
            (ordinaryIota F ζ hζ
              (KPHilbert.B3 F ζ hζ (Sum.inr q) π (KPTameCompact.unitInclusion F q u) ^
                ((i.val : ℤ) + 1)) : ℂ) := by
  obtain ⟨M, hM⟩ := eventual_inverse_root_inner_haar_value F ζ hζ q S P hP
    htame hnormalized μ π hπ
  refine ⟨max M 1, ?_⟩
  intro m hm i f hf u
  have hmM : M ≤ m := (le_max_left _ _).trans hm
  have hmpos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hm)
  let g := eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
    KPPGLLocalCover.N F ζ hζ (Sum.inr q)
      (-(KPTameCompact.unitInclusion F q u : LocalField F q) / π)
  let f₀ := (scalarCoordinateEquiv F ζ hζ q S P hP .minus).symm f
  let φ₀ := (compactTrivialization S.borel P S.iwasawa .minus 0).symm f₀
  let A : Set (LocalField F q) := (fun t : LocalField F q =>
    ((π ^ ((i.val : ℤ) + 1) : (LocalField F q)ˣ) : LocalField F q) /
      ((KPTameCompact.unitInclusion F q u : LocalField F q) + π * t)) ''
        rootLevelSet F ζ hζ q m
  let a : LocalField F q := ((π ^ ((i.val : ℤ) + 1) /
    KPTameCompact.unitInclusion F q u : (LocalField F q)ˣ) : LocalField F q)
  let c : (LocalField F q)ˣ := π ^ ((i.val : ℤ) + 2) /
    (KPTameCompact.unitInclusion F q u)^2
  let C : Set (LocalField F q) := (fun t : LocalField F q => a - (c : LocalField F q)*t) ''
    ((valuation (LocalField F q)).integer : Set (LocalField F q))
  have hI : IsCompact ((valuation (LocalField F q)).integer : Set (LocalField F q)) := by
    have hr := isCompact_range (continuous_subtype_val :
      Continuous (fun x : ↥(valuation (LocalField F q)).integer => (x : LocalField F q)))
    convert hr using 1
    ext x
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩
  have hC : IsCompact C := hI.image (continuous_const.sub (continuous_const.mul continuous_id))
  have hmC : MeasurableSet C := hC.measurableSet
  have hAC : A ⊆ C := by
    dsimp [A]
    rw [rootLevelSet_eq_congruence_ideal F q ζ hζ S P m hmpos,
      fullDiagonal_inverse_root_ideal_image F q π hπ u i]
    apply Set.image_mono
    rintro _ ⟨t, _, rfl⟩
    exact t.property
  have hscalar (x : ActualCover F ζ hζ q) : (f₀.val x).val 1 = f.val x := by
    have he := congrArg (fun z : scalarSections F ζ hζ q S P hP .minus => z.val x)
      ((scalarCoordinateEquiv F ζ hζ q S P hP .minus).apply_symm_apply f)
    exact he
  have hz (v : LocalField F q) : reverseIntegrand F ζ hζ q S P φ₀ g 0 v =
      f.val (kernelW (LocalField F q) S.borel .minus *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) v * g) := by
    unfold reverseIntegrand
    rw [neg_zero, LinearEquiv.apply_symm_apply]
    rw [(S.openCell P).upper_eq]
    exact hscalar _
  obtain ⟨_, hoff, hvalue⟩ := hM m hmM i f hf u
  have hsupp : ∀ s v, v ∉ C → reverseIntegrand F ζ hζ q S P φ₀ g s v = 0 := by
    intro s v hv
    have hvA : v ∉ A := fun h => hv (hAC h)
    have hz0 : reverseIntegrand F ζ hζ q S P φ₀ g 0 v = 0 := (hz v).trans (hoff v hvA)
    let x := kernelW (LocalField F q) S.borel .minus *
      (S.borel.upperRoot (Multiplicative.ofAdd v) : ActualCover F ζ hζ q) * g
    have he0 := initialCoordinate_monomial F ζ hζ q S P .minus φ₀ x 1 0
    have hes := initialCoordinate_monomial F ζ hζ q S P .minus φ₀ x 1 s
    have hu0 : (evaluationUnit (LocalField F q) .minus 0 : ℂ) = 1 := by
      simp [evaluationUnit, rUnit, r]
    rw [hu0, one_zpow, mul_one] at he0
    change reverseIntegrand F ζ hζ q S P φ₀ g 0 v = _ at he0
    rw [← he0, hz0, zero_mul] at hes
    exact hes
  obtain ⟨J, hJ, hφ⟩ := actual_common_level F ζ hζ q S P .minus φ₀
  let φ : compactLevel S.borel P S.iwasawa .minus J := ⟨φ₀, hφ⟩
  have hend := compact_reverse_endpoint F ζ hζ q S P μ hμ J hJ φ g C hC hmC hsupp
  dsimp only
  refine ⟨⟨C, hC, hmC, fun s => ⟨hend.1 s, hsupp s⟩⟩, ?_⟩
  have hback : compactTrivialization S.borel P S.iwasawa .minus 0 φ.val = f₀ :=
    (compactTrivialization S.borel P S.iwasawa .minus 0).apply_symm_apply f₀
  rw [hback] at hend
  exact hend.2.trans ((integral_congr_ae (Filter.Eventually.of_forall hz)).trans hvalue)

end DedekindZetaZeroFree.TameInverseRootValueAudit

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.WeightedWeylCenterCharacters
section







open scoped NumberField Valued

namespace DedekindZetaZeroFree.KPActualResidueSources
open NumberField IsDedekindDomain
open KPLocalPrincipalSeries KPRankOneCenterInducedDiagonalComparison
open KPActualScalarBinding

noncomputable section

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

local notation "K" => KPExceptionalRaw.LocalField F q
local notation "H₀" => KPExceptionalRaw.actualTorus F ζ hζ q

private theorem np_mul (x y : Kˣ) (z : ℂ) :
    normPower K (x*y) z = normPower K x z * normPower K y z := by
  rw [normPower, localAbs_mul, Real.log_mul (localAbs_pos K x).ne' (localAbs_pos K y).ne',
    Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

private theorem np_add (x : Kˣ) (z w : ℂ) :
    normPower K x (z+w) = normPower K x z * normPower K x w := by
  simp only [normPower, add_mul, Complex.exp_add]

private theorem np_inv (x : Kˣ) (z : ℂ) : normPower K x⁻¹ z = normPower K x (-z) := by
  have h : localAbs K x⁻¹ = (localAbs K x)⁻¹ := by
    have hh := localAbs_mul K x x⁻¹
    simp only [mul_inv_cancel, localAbs_one] at hh
    exact eq_inv_of_mul_eq_one_right hh.symm
  simp only [normPower, h, Real.log_inv, Complex.ofReal_neg, mul_neg, neg_mul]

private theorem pgl_diagonal_injective (L : Type*) [Field L] (u v : Lˣ)
    (huv : Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d L u 1) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d L v 1)) : u = v := by
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp huv
  have h11 := congrArg (fun g : GL (Fin 2) L => (g : Matrix (Fin 2) (Fin 2) L) 1 1) hc
  have h00 := congrArg (fun g : GL (Fin 2) L => (g : Matrix (Fin 2) (Fin 2) L) 0 0) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar, Matrix.diagonal_apply] at h11 h00
  apply Units.ext
  calc
    (u : L) = (u : L) * (c : L) := by simp [h11]
    _ = (v : L) := h00

private theorem pgl_weyl_diagonal (L : Type*) [Field L] (u : Lˣ) :
    Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w L) *
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d L u⁻¹ 1) =
    Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d L u 1) *
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w L) := by
  rw [← map_mul, ← map_mul]
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨u, ?_⟩
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar, Matrix.diagonal_apply]

private theorem coord_weyl (S : ActualKPBinding F ζ hζ q) (h : H₀) :
    S.borel.coordinate (S.borel.weyl h) = (S.borel.coordinate h)⁻¹ := by
  apply pgl_diagonal_injective
  rw [← S.borel.torus_projection, S.borel.weyl_from_lift, map_mul, map_mul,
    map_inv, S.borel.liftedW_projection, S.borel.torus_projection]
  apply mul_left_cancel (a := Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w K))
  simp only [← mul_assoc, mul_inv_cancel, one_mul]
  exact (pgl_weyl_diagonal K (S.borel.coordinate h)).symm

private theorem weyl_twice (S : ActualKPBinding F ζ hζ q) (h : H₀) :
    S.borel.weyl (S.borel.weyl h) = h := by
  have hw : S.borel.liftedW ^ 2 = 1 := by
    rw [(S.openCell S.polarization).weyl_eq]
    simpa only [KPRankOneOpenCellKernel.signedWeyl,
      KPRankOneOpenCellKernel.signedWeyl_eq_prescribed_signed, KPPGLLocalCover.signedW] using
      KPPGLLocalCover.signedW_sq F ζ hζ (Sum.inr q)
  have hwi : S.borel.liftedW⁻¹ = S.borel.liftedW :=
    inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hw)
  apply Subtype.val_injective
  change (S.borel.weyl (S.borel.weyl h) : KPExceptionalRaw.ActualCover F ζ hζ q) = h
  rw [← S.torus_full, S.borel.weyl_from_lift, S.borel.weyl_from_lift, S.torus_full, hwi]
  simp only [← mul_assoc, ← pow_two, hw, one_mul]
  rw [mul_assoc, ← pow_two, hw, mul_one]

private theorem weyl_sheet (S : ActualKPBinding F ζ hζ q) (e : rootsOfUnity 3 F) :
    S.borel.weylCenter (S.central e) = S.central e := by
  apply Subtype.ext
  apply Subtype.ext
  rw [S.borel.weylCenter_coe, ← S.torus_full, S.borel.weyl_from_lift,
    S.torus_full, S.central_actual]
  have hc := Subgroup.mem_center_iff.mp
    (KPPGLLocalCover.centralInjection_range_le_center F ζ hζ (Sum.inr q) ⟨e,rfl⟩)
    S.borel.liftedW
  rw [mul_assoc, ← hc, ← mul_assoc, inv_mul_cancel, one_mul]

private theorem coord_sheet (S : ActualKPBinding F ζ hζ q) (e : rootsOfUnity 3 F) :
    S.borel.coordinate (S.central e : H₀) = 1 := by
  have he : (S.central e : H₀) = (S.openCell S.polarization).centralTorus e := by
    apply Subtype.ext
    rw [S.central_actual, ← S.torus_full]
    exact ((S.openCell S.polarization).central_eq e).symm
  rw [he]
  exact (S.openCell S.polarization).central_coordinate e

private theorem center_law (S : ActualKPBinding F ζ hζ q) (c : S.heisenberg.C) :
    (S.heisenberg.ω (S.borel.weylCenter c) : ℂ) = (S.heisenberg.ω c : ℂ) *
      normPower K (S.borel.coordinate (c : H₀)) (-1/3) := by
  obtain ⟨e,x,y,rfl⟩ := S.center_parameterization c
  rw [map_mul, weyl_sheet, S.borel.weyl_cube, map_mul, map_mul, Units.val_mul,
    Units.val_mul, S.borel.exceptional_cube, S.borel.exceptional_cube]
  simp only [Subgroup.coe_mul, map_mul, coord_sheet, S.borel.cube_coordinate, one_mul,
    inv_div]
  rw [show (y / x)^3 = ((x/y)^3)⁻¹ by rw [← inv_pow, inv_div], np_inv]
  rw [mul_assoc, ← np_add]
  congr 2
  norm_num

theorem actual_center_weighted_weyl (S : KPActualScalarBinding.ActualKPBinding F ζ hζ q) :
    ∃ E : KPRankOneCenterInducedDiagonalComparison.CenterModule S.heisenberg ≃ₗ[ℂ]
        KPRankOneCenterInducedDiagonalComparison.CenterModule S.heisenberg,
      (∀ (f : KPRankOneCenterInducedDiagonalComparison.CenterModule S.heisenberg)
          (h : KPExceptionalRaw.actualTorus F ζ hζ q),
        (E f).val h =
          KPLocalPrincipalSeries.normPower (KPExceptionalRaw.LocalField F q)
            (S.borel.coordinate h) (1 / 3 : ℂ) * f.val (S.borel.weyl h)) ∧
      (∀ f : KPRankOneCenterInducedDiagonalComparison.CenterModule S.heisenberg, E (E f) = f) ∧
      (∀ (a : KPExceptionalRaw.actualTorus F ζ hζ q)
          (f : KPRankOneCenterInducedDiagonalComparison.CenterModule S.heisenberg),
        E ((KPRankOneCenterInducedDiagonalComparison.centerTorus F ζ hζ q
            S.heisenberg S.borel KPLocalPrincipalSeries.Sign.minus) a f) =
          KPLocalPrincipalSeries.normPower (KPExceptionalRaw.LocalField F q)
            (S.borel.coordinate a) (-1 / 3 : ℂ) •
            (KPRankOneCenterInducedDiagonalComparison.centerTorus F ζ hζ q
              S.heisenberg S.borel KPLocalPrincipalSeries.Sign.plus) a (E f)) := by
  let W : CenterModule S.heisenberg →ₗ[ℂ] CenterModule S.heisenberg := {
    toFun := fun f => ⟨fun h => normPower K (S.borel.coordinate h) (1/3) * f.val (S.borel.weyl h), by
      intro c h
      change normPower K (S.borel.coordinate ((c : H₀)*h)) (1/3) *
          f.val (S.borel.weyl ((c : H₀)*h)) = _
      rw [map_mul, np_mul, map_mul, ← S.borel.weylCenter_coe,
        f.property (S.borel.weylCenter c) (S.borel.weyl h)]
      change normPower K (S.borel.coordinate (c : H₀)) (1/3) * normPower K (S.borel.coordinate h) (1/3) *
        ((S.heisenberg.ω (S.borel.weylCenter c) : ℂ) * f.val (S.borel.weyl h)) =
        (S.heisenberg.ω c : ℂ) * (normPower K (S.borel.coordinate h) (1/3) * f.val (S.borel.weyl h))
      rw [center_law]
      have hc : normPower K (S.borel.coordinate (c : H₀)) (1/3) *
          normPower K (S.borel.coordinate (c : H₀)) (-1/3) = 1 := by
        rw [← np_add]
        norm_num [normPower]
      calc
        _ = (normPower K (S.borel.coordinate (c : H₀)) (1/3) *
          normPower K (S.borel.coordinate (c : H₀)) (-1/3)) *
          ((S.heisenberg.ω c : ℂ) * (normPower K (S.borel.coordinate h) (1/3) * f.val (S.borel.weyl h))) := by ring
        _ = _ := by rw [hc, one_mul]⟩
    map_add' := by
      intro f g
      apply Subtype.ext
      funext h
      exact mul_add _ _ _
    map_smul' := by
      intro z f
      apply Subtype.ext
      funext h
      change _ * (z * _) = z * (_ * _)
      ring }
  have hW : ∀ f, W (W f) = f := by
    intro f
    apply Subtype.ext
    funext h
    change normPower K (S.borel.coordinate h) (1/3) *
      (normPower K (S.borel.coordinate (S.borel.weyl h)) (1/3) *
        f.val (S.borel.weyl (S.borel.weyl h))) = f.val h
    rw [coord_weyl, np_inv, weyl_twice, ← mul_assoc, ← np_add]
    norm_num [normPower]
  let E : CenterModule S.heisenberg ≃ₗ[ℂ] CenterModule S.heisenberg := {
    __ := W
    invFun := W
    left_inv := hW
    right_inv := hW }
  refine ⟨E, fun f h => rfl, hW, ?_⟩
  intro a f
  apply Subtype.ext
  funext h
  change normPower K (S.borel.coordinate h) (1/3) *
      f.val (S.borel.weyl h * S.borel.weyl a) =
    normPower K (S.borel.coordinate a) (-1/3) *
      (normPower K (S.borel.coordinate (h*a)) (1/3) * f.val (S.borel.weyl (h*a)))
  rw [map_mul, map_mul, np_mul]
  have ha : normPower K (S.borel.coordinate a) (-1/3) *
      normPower K (S.borel.coordinate a) (1/3) = 1 := by
    rw [← np_add]
    norm_num [normPower]
  calc
    _ = (normPower K (S.borel.coordinate a) (-1/3) * normPower K (S.borel.coordinate a) (1/3)) *
      (normPower K (S.borel.coordinate h) (1/3) * f.val (S.borel.weyl h * S.borel.weyl a)) := by rw [ha, one_mul]
    _ = _ := by ring

end
end DedekindZetaZeroFree.KPActualResidueSources

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.WeightedCompactTrivialization
section






open scoped NumberField Valued
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPActualResidueSources

open KPLocalPrincipalSeries KPRankOneCenterInducedDiagonalComparison

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in

theorem actual_weighted_compact_trivialization
    (S : KPActualScalarBinding.ActualKPBinding F ζ hζ q)
    (I : IwasawaData S.borel)
    (E : CenterModule S.heisenberg ≃ₗ[ℂ] CenterModule S.heisenberg)
    (hE : ∀ (f : CenterModule S.heisenberg)
      (h : KPExceptionalRaw.actualTorus F ζ hζ q),
      (E f).val h =
        normPower (KPExceptionalRaw.LocalField F q) (S.borel.coordinate h) (1 / 3) *
          f.val (S.borel.weyl h))
    (J : CompactOpenLevel (KPRankOneOpenCellKernel.Cover F ζ hζ q))
    (hJ : J.toOpenSubgroup ≤ I.compact.toOpenSubgroup) :
    ∃ (EJminus : centerCompactLevel F ζ hζ q S.heisenberg S.borel I .minus J ≃ₗ[ℂ]
        centerCompactLevel F ζ hζ q S.heisenberg S.borel I .plus J)
      (EJplus : centerCompactLevel F ζ hζ q S.heisenberg S.borel I .plus J ≃ₗ[ℂ]
        centerCompactLevel F ζ hζ q S.heisenberg S.borel I .minus J),
      EJplus = EJminus.symm ∧
      (∀ (φ : centerCompactLevel F ζ hζ q S.heisenberg S.borel I .minus J)
        (k : I.compact.toOpenSubgroup),
        (EJminus φ).val.val k = E (φ.val.val k)) ∧
      (∀ (φ : centerCompactLevel F ζ hζ q S.heisenberg S.borel I .plus J)
        (k : I.compact.toOpenSubgroup),
        (EJplus φ).val.val k = E (φ.val.val k)) ∧
      (∀ (s : ℂ)
        (φ : centerCompactLevel F ζ hζ q S.heisenberg S.borel I .minus J)
        (g : KPRankOneOpenCellKernel.Cover F ζ hζ q)
        (h : KPExceptionalRaw.actualTorus F ζ hζ q),
        (E ((centerCompactTrivialization F ζ hζ q S.heisenberg S.borel I
          .minus (-s) φ.val).val g)).val h =
        ((centerCompactTrivialization F ζ hζ q S.heisenberg S.borel I
          .plus (-s - 1 / 3) (EJminus φ).val).val g).val h) ∧
      (∀ (s : ℂ)
        (φ : centerCompactLevel F ζ hζ q S.heisenberg S.borel I .plus J)
        (g : KPRankOneOpenCellKernel.Cover F ζ hζ q)
        (h : KPExceptionalRaw.actualTorus F ζ hζ q),
        (E ((centerCompactTrivialization F ζ hζ q S.heisenberg S.borel I
          .plus s φ.val).val g)).val h =
        ((centerCompactTrivialization F ζ hζ q S.heisenberg S.borel I
          .minus (s + 1 / 3) (EJplus φ).val).val g).val h) := by
  obtain ⟨E₀, hE₀, hInv₀, hAct₀⟩ := actual_center_weighted_weyl F ζ hζ q S
  have heq : E = E₀ := by
    apply LinearEquiv.ext
    intro f
    apply Subtype.ext
    funext h
    exact (hE f h).trans (hE₀ f h).symm
  have hInv : ∀ f, E (E f) = f := heq ▸ hInv₀
  have hAct : ∀ a f,
      E ((centerTorus F ζ hζ q S.heisenberg S.borel .minus) a f) =
        normPower (KPExceptionalRaw.LocalField F q) (S.borel.coordinate a) (-1/3) •
          (centerTorus F ζ hζ q S.heisenberg S.borel .plus) a (E f) := heq ▸ hAct₀
  have hActPlus : ∀ a f,
      E ((centerTorus F ζ hζ q S.heisenberg S.borel .plus) a f) =
        normPower (KPExceptionalRaw.LocalField F q) (S.borel.coordinate a) (1/3) •
          (centerTorus F ζ hζ q S.heisenberg S.borel .minus) a (E f) := by
    intro a f
    have h := congrArg E (hAct a (E f))
    simp only [hInv, map_smul] at h
    have hn : normPower (KPExceptionalRaw.LocalField F q) (S.borel.coordinate a) (1/3) *
        normPower (KPExceptionalRaw.LocalField F q) (S.borel.coordinate a) (-1/3) = 1 := by
      simp only [normPower, ← Complex.exp_add, ← add_mul]
      norm_num
    have hh := congrArg (normPower (KPExceptionalRaw.LocalField F q) (S.borel.coordinate a) (1/3) • ·) h
    simpa only [smul_smul, hn, one_smul] using hh.symm
  have hCompact (ε : Sign) (b : S.borel.B)
      (hb : (b : KPRankOneOpenCellKernel.Cover F ζ hζ q) ∈ I.compact.toOpenSubgroup)
      (f : CenterModule S.heisenberg) :
      E (centerInducingAction F ζ hζ q S.heisenberg S.borel ε 0 b f) =
        centerInducingAction F ζ hζ q S.heisenberg S.borel
          (if ε = .plus then .minus else .plus) 0 b (E f) := by
    have hn : ∀ z : ℂ, normPower (KPExceptionalRaw.LocalField F q)
        (S.borel.coordinate (S.borel.retract b)) z = 1 := by
      intro z
      simp [normPower, I.intersection_norm b hb]
    change E (inducingScalar S.borel 0 b •
      (centerTorus F ζ hζ q S.heisenberg S.borel ε) (S.borel.retract b) f) =
        inducingScalar S.borel 0 b • (centerTorus F ζ hζ q S.heisenberg S.borel
          (if ε = .plus then .minus else .plus)) (S.borel.retract b) (E f)
    cases ε <;> simp only [map_smul, hAct, hActPlus, hn, one_smul,
      reduceCtorEq, ite_true, ite_false]
  let M (ε : Sign) : centerCompactLevel F ζ hζ q S.heisenberg S.borel I ε J →ₗ[ℂ]
      centerCompactLevel F ζ hζ q S.heisenberg S.borel I
        (if ε = .plus then .minus else .plus) J := {
    toFun := fun φ => ⟨⟨fun k => E (φ.val.val k), by
      constructor
      · intro b k k' hk
        have hb : (b : KPRankOneOpenCellKernel.Cover F ζ hζ q) ∈ I.compact.toOpenSubgroup := by
          have he : (b : KPRankOneOpenCellKernel.Cover F ζ hζ q) = (k' : KPRankOneOpenCellKernel.Cover F ζ hζ q) * (k : KPRankOneOpenCellKernel.Cover F ζ hζ q)⁻¹ := by
            rw [hk, mul_inv_cancel_right]
          rw [he]
          exact I.compact.toOpenSubgroup.mul_mem k'.property (I.compact.toOpenSubgroup.inv_mem k.property)
        change E (φ.val.val k') = _
        rw [φ.val.property.1 b k k' hk]
        exact hCompact ε b hb _
      · obtain ⟨L,hL⟩ := φ.val.property.2
        refine ⟨L, ?_⟩
        intro l hl
        funext k
        exact congrArg E (congrFun (hL l hl) k)⟩, by
      intro j k k' hk
      exact congrArg E (φ.property j k k' hk)⟩
    map_add' := by
      intro φ ψ
      apply Subtype.ext
      apply Subtype.ext
      funext k
      exact E.map_add _ _
    map_smul' := by
      intro c φ
      apply Subtype.ext
      apply Subtype.ext
      funext k
      exact E.map_smul c _ }
  let EM : centerCompactLevel F ζ hζ q S.heisenberg S.borel I .minus J ≃ₗ[ℂ]
      centerCompactLevel F ζ hζ q S.heisenberg S.borel I .plus J := {
    __ := M .minus
    invFun := M .plus
    left_inv := by
      intro φ
      apply Subtype.ext
      apply Subtype.ext
      funext k
      exact hInv _
    right_inv := by
      intro φ
      apply Subtype.ext
      apply Subtype.ext
      funext k
      exact hInv _ }
  refine ⟨EM, EM.symm, rfl, fun φ k => rfl, fun φ k => rfl, ?_, ?_⟩
  · intro s φ g h
    change (E (centerInducingAction F ζ hζ q S.heisenberg S.borel .minus (-s)
      (I.borelPart g) (φ.val.val (I.compactPart g)))).val h =
      (centerInducingAction F ζ hζ q S.heisenberg S.borel .plus (-s-1/3)
        (I.borelPart g) (E (φ.val.val (I.compactPart g)))).val h
    change (E (inducingScalar S.borel (-s) (I.borelPart g) •
      (centerTorus F ζ hζ q S.heisenberg S.borel .minus) (S.borel.retract (I.borelPart g))
        (φ.val.val (I.compactPart g)))).val h =
      (inducingScalar S.borel (-s-1/3) (I.borelPart g) •
        (centerTorus F ζ hζ q S.heisenberg S.borel .plus) (S.borel.retract (I.borelPart g))
          (E (φ.val.val (I.compactPart g)))).val h
    rw [E.map_smul, hAct, smul_smul]
    have he : inducingScalar S.borel (-s) (I.borelPart g) *
        normPower (KPExceptionalRaw.LocalField F q)
          (S.borel.coordinate (S.borel.retract (I.borelPart g))) (-1/3) =
        inducingScalar S.borel (-s-1/3) (I.borelPart g) := by
      unfold inducingScalar
      rw [mul_assoc]
      congr 1
      simp only [normPower, ← Complex.exp_add]
      congr 1
      ring
    rw [he]
  · intro s φ g h
    change (E (centerInducingAction F ζ hζ q S.heisenberg S.borel .plus s
      (I.borelPart g) (φ.val.val (I.compactPart g)))).val h =
      (centerInducingAction F ζ hζ q S.heisenberg S.borel .minus (s+1/3)
        (I.borelPart g) (E (φ.val.val (I.compactPart g)))).val h
    change (E (inducingScalar S.borel s (I.borelPart g) •
      (centerTorus F ζ hζ q S.heisenberg S.borel .plus) (S.borel.retract (I.borelPart g))
        (φ.val.val (I.compactPart g)))).val h =
      (inducingScalar S.borel (s+1/3) (I.borelPart g) •
        (centerTorus F ζ hζ q S.heisenberg S.borel .minus) (S.borel.retract (I.borelPart g))
          (E (φ.val.val (I.compactPart g)))).val h
    rw [E.map_smul, hActPlus, smul_smul]
    have he : inducingScalar S.borel s (I.borelPart g) *
        normPower (KPExceptionalRaw.LocalField F q)
          (S.borel.coordinate (S.borel.retract (I.borelPart g))) (1/3) =
        inducingScalar S.borel (s+1/3) (I.borelPart g) := by
      unfold inducingScalar
      rw [mul_assoc]
      congr 1
      simp only [normPower, ← Complex.exp_add]
      congr 1
      ring
    rw [he]

end
end DedekindZetaZeroFree.KPActualResidueSources

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.WeightedWeylKernelsAndGammaCorrections
section






open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPActualResidueSources

open KPLocalPrincipalSeries KPRankOneCenterInducedDiagonalComparison
open KPRankOneShellContinuation KPActualScalarBinding

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

theorem actual_kernelW_sign_flip (S : ActualKPBinding F ζ hζ q) (ε : Sign) :
    kernelW (KPExceptionalRaw.LocalField F q) S.borel ε =
      kernelW (KPExceptionalRaw.LocalField F q) S.borel (targetSign ε) := by
  have hw : S.borel.liftedW ^ 2 = 1 := by
    rw [(S.openCell S.polarization).weyl_eq]
    simpa only [KPRankOneOpenCellKernel.signedWeyl,
      KPRankOneOpenCellKernel.signedWeyl_eq_prescribed_signed, KPPGLLocalCover.signedW] using
      KPPGLLocalCover.signedW_sq F ζ hζ (Sum.inr q)
  have hi : S.borel.liftedW⁻¹ = S.borel.liftedW :=
    inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hw)
  cases ε <;> simp [targetSign, kernelW, hi]

theorem actual_weighted_reflection_chamber (ε : Sign) (s : ℂ) :
    convergenceHalfPlane ε s ↔ convergenceHalfPlane (targetSign ε) (-s - 1/3) := by
  cases ε <;> simp [convergenceHalfPlane, targetSign] <;> constructor <;> intro h <;> linarith

variable (S : ActualKPBinding F ζ hζ q) (I : IwasawaData S.borel)
variable (E : CenterModule S.heisenberg ≃ₗ[ℂ] CenterModule S.heisenberg)
variable (hE : ∀ (f : CenterModule S.heisenberg)
  (h : KPExceptionalRaw.actualTorus F ζ hζ q),
  (E f).val h = normPower (KPExceptionalRaw.LocalField F q)
    (S.borel.coordinate h) (1/3) * f.val (S.borel.weyl h))
variable (J : CompactOpenLevel (KPRankOneOpenCellKernel.Cover F ζ hζ q))
variable (hJ : J.toOpenSubgroup ≤ I.compact.toOpenSubgroup)

def actualWeightedLevelFlip (ε : Sign) :
    centerCompactLevel F ζ hζ q S.heisenberg S.borel I (sourceSign ε) J ≃ₗ[ℂ]
      centerCompactLevel F ζ hζ q S.heisenberg S.borel I (targetSign ε) J :=
  match ε with
  | .plus => Classical.choose (Classical.choose_spec
      (actual_weighted_compact_trivialization F ζ hζ q S I E hE J hJ))
  | .minus => Classical.choose
      (actual_weighted_compact_trivialization F ζ hζ q S I E hE J hJ)

theorem actualWeightedLevelFlip_apply (ε : Sign)
    (φ : centerCompactLevel F ζ hζ q S.heisenberg S.borel I (sourceSign ε) J)
    (k : I.compact.toOpenSubgroup) :
    (actualWeightedLevelFlip F ζ hζ q S I E hE J hJ ε φ).val.val k = E (φ.val.val k) := by
  have hs := Classical.choose_spec (Classical.choose_spec
    (actual_weighted_compact_trivialization F ζ hζ q S I E hE J hJ))
  cases ε
  · exact hs.2.2.1 φ k
  · exact hs.2.1 φ k

theorem actual_weighted_signed_kernel (ε : Sign) (s : ℂ)
    (φ : centerCompactLevel F ζ hζ q S.heisenberg S.borel I (sourceSign ε) J)
    (x : KPExceptionalRaw.LocalField F q)
    (g : KPRankOneOpenCellKernel.Cover F ζ hζ q)
    (h : KPExceptionalRaw.actualTorus F ζ hζ q) :
    (E ((centerCompactTrivialization F ζ hζ q S.heisenberg S.borel I
      (sourceSign ε) (sourceParameter ε s) φ.val).val
      (kernelW (KPExceptionalRaw.LocalField F q) S.borel ε *
        (S.borel.upperRoot (Multiplicative.ofAdd x) : KPRankOneOpenCellKernel.Cover F ζ hζ q) * g))).val h =
    ((centerCompactTrivialization F ζ hζ q S.heisenberg S.borel I
      (sourceSign (targetSign ε)) (sourceParameter (targetSign ε) (-s - 1/3))
      (actualWeightedLevelFlip F ζ hζ q S I E hE J hJ ε φ).val).val
      (kernelW (KPExceptionalRaw.LocalField F q) S.borel (targetSign ε) *
        (S.borel.upperRoot (Multiplicative.ofAdd x) : KPRankOneOpenCellKernel.Cover F ζ hζ q) * g)).val h := by
  rw [actual_kernelW_sign_flip F ζ hζ q S ε]
  have hs := Classical.choose_spec (Classical.choose_spec
    (actual_weighted_compact_trivialization F ζ hζ q S I E hE J hJ))
  cases ε
  · have hp : sourceParameter (targetSign .plus) (-s - 1/3) = s + 1/3 := by
      simp [sourceParameter, targetSign, add_comm]
    rw [hp]
    exact hs.2.2.2.2 s φ _ h
  · exact hs.2.2.2.1 s φ _ h

theorem actual_weighted_integral_coordinate (μ : Measure (KPExceptionalRaw.LocalField F q))
    (ε : Sign) (s : ℂ)
    (φ : centerCompactLevel F ζ hζ q S.heisenberg S.borel I (sourceSign ε) J)
    (g : KPRankOneOpenCellKernel.Cover F ζ hζ q)
    (h : KPExceptionalRaw.actualTorus F ζ hζ q) :
    normPower (KPExceptionalRaw.LocalField F q) (S.borel.coordinate h) (1/3) *
      centerIntegralCoordinate F ζ hζ q S.heisenberg S.borel μ ε s
        (centerCompactTrivialization F ζ hζ q S.heisenberg S.borel I
          (sourceSign ε) (sourceParameter ε s) φ.val) g (S.borel.weyl h) =
    centerIntegralCoordinate F ζ hζ q S.heisenberg S.borel μ (targetSign ε) (-s - 1/3)
      (centerCompactTrivialization F ζ hζ q S.heisenberg S.borel I
        (sourceSign (targetSign ε)) (sourceParameter (targetSign ε) (-s - 1/3))
        (actualWeightedLevelFlip F ζ hζ q S I E hE J hJ ε φ).val) g h := by
  unfold centerIntegralCoordinate
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  have hh := actual_weighted_signed_kernel F ζ hζ q S I E hE J hJ ε s φ x g h
  rw [hE] at hh
  simpa only [(S.openCell S.polarization).upper_eq] using hh

theorem actual_weighted_numerator_chamber
    (μ : Measure (KPExceptionalRaw.LocalField F q)) (ε : Sign)
    (p : CenterLevelLaurentOperator F ζ hζ q S.heisenberg S.borel I J ε)
    (p' : CenterLevelLaurentOperator F ζ hζ q S.heisenberg S.borel I J (targetSign ε))
    (hp : IsCenterLevelNumerator F ζ hζ q S.heisenberg S.borel I J μ ε p)
    (hp' : IsCenterLevelNumerator F ζ hζ q S.heisenberg S.borel I J μ (targetSign ε) p')
    (s : ℂ) (hs : convergenceHalfPlane ε s)
    (φ : centerCompactLevel F ζ hζ q S.heisenberg S.borel I (sourceSign ε) J)
    (k : I.compact.toOpenSubgroup) (h : KPExceptionalRaw.actualTorus F ζ hζ q) :
    denominator (KPExceptionalRaw.LocalField F q) (targetSign ε) (-s - 1/3) *
      normPower (KPExceptionalRaw.LocalField F q) (S.borel.coordinate h) (1/3) *
      ((centerEvaluate F ζ hζ q S.heisenberg S.borel I J ε p
        (evaluationUnit (KPExceptionalRaw.LocalField F q) ε s) φ).val.val k).val (S.borel.weyl h) =
    denominator (KPExceptionalRaw.LocalField F q) ε s *
      ((centerEvaluate F ζ hζ q S.heisenberg S.borel I J (targetSign ε) p'
        (evaluationUnit (KPExceptionalRaw.LocalField F q) (targetSign ε) (-s - 1/3))
        (actualWeightedLevelFlip F ζ hζ q S I E hE J hJ ε φ)).val.val k).val h := by
  rw [hp s hs φ k (S.borel.weyl h),
    hp' (-s - 1/3) ((actual_weighted_reflection_chamber ε s).mp hs)]
  have hi := actual_weighted_integral_coordinate F ζ hζ q S I E hE J hJ μ ε s φ k h
  calc
    _ = denominator (KPExceptionalRaw.LocalField F q) ε s *
        (denominator (KPExceptionalRaw.LocalField F q) (targetSign ε) (-s - 1/3) *
          (normPower (KPExceptionalRaw.LocalField F q) (S.borel.coordinate h) (1/3) *
            centerIntegralCoordinate F ζ hζ q S.heisenberg S.borel μ ε s
              (centerCompactTrivialization F ζ hζ q S.heisenberg S.borel I
                (sourceSign ε) (sourceParameter ε s) φ.val) k (S.borel.weyl h))) := by ring
    _ = _ := by rw [hi]

end
end DedekindZetaZeroFree.KPActualResidueSources

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.WeightedNumeratorNaturality
section






open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.KPActualResidueSources

open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPRankOneCenterInducedDiagonalComparison
open KPRankOneShellContinuation KPActualScalarBinding

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
private theorem evaluation_analytic (ε : Sign) (s : ℂ) :
    AnalyticAt ℂ (fun z => (evaluationUnit (KPExceptionalRaw.LocalField F q) ε z : ℂ)) s := by
  cases ε
  · change AnalyticAt ℂ (fun z => KPRankOneRootParameter.r (KPExceptionalRaw.LocalField F q) z) s
    unfold KPRankOneRootParameter.r
    fun_prop
  · change AnalyticAt ℂ (fun z => (KPRankOneRootParameter.r (KPExceptionalRaw.LocalField F q) z)⁻¹) s
    apply AnalyticAt.inv
    · unfold KPRankOneRootParameter.r
      fun_prop
    · exact Complex.exp_ne_zero _

private theorem denominator_analytic (ε : Sign) (s : ℂ) :
    AnalyticAt ℂ (fun z => denominator (KPExceptionalRaw.LocalField F q) ε z) s := by
  cases ε <;> unfold denominator KPRankOneRootParameter.t KPRankOneRootParameter.r <;> dsimp
  · fun_prop
  · apply AnalyticAt.sub analyticAt_const
    apply AnalyticAt.mul analyticAt_const
    apply AnalyticAt.pow
    apply AnalyticAt.inv
    · fun_prop
    · exact Complex.exp_ne_zero _

private theorem scalar_laurent_analytic {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (p : ℤ →₀ V) (l : V →ₗ[ℂ] ℂ)
    (u : ℂ → ℂˣ) (s : ℂ)
    (hu : AnalyticAt ℂ (fun z => (u z : ℂ)) s) :
    AnalyticAt ℂ (fun z => l (p.sum (fun n v => (u z : ℂ)^n • v))) s := by
  classical
  simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro n hn
  exact (hu.zpow (Units.ne_zero (u s))).mul analyticAt_const

variable (S : ActualKPBinding F ζ hζ q) (I : IwasawaData S.borel)
variable (E : CenterModule S.heisenberg ≃ₗ[ℂ] CenterModule S.heisenberg)
variable (hE : ∀ (f : CenterModule S.heisenberg) (h : KPExceptionalRaw.actualTorus F ζ hζ q),
  (E f).val h = normPower (KPExceptionalRaw.LocalField F q) (S.borel.coordinate h) (1/3) * f.val (S.borel.weyl h))
variable (J : CompactOpenLevel (KPRankOneOpenCellKernel.Cover F ζ hζ q))
variable (hJ : J.toOpenSubgroup ≤ I.compact.toOpenSubgroup)

theorem actual_weighted_numerator_all_parameters
    (μ : Measure (KPExceptionalRaw.LocalField F q)) (ε : Sign)
    (p : CenterLevelLaurentOperator F ζ hζ q S.heisenberg S.borel I J ε)
    (p' : CenterLevelLaurentOperator F ζ hζ q S.heisenberg S.borel I J (targetSign ε))
    (hp : IsCenterLevelNumerator F ζ hζ q S.heisenberg S.borel I J μ ε p)
    (hp' : IsCenterLevelNumerator F ζ hζ q S.heisenberg S.borel I J μ (targetSign ε) p')
    (s : ℂ)
    (φ : centerCompactLevel F ζ hζ q S.heisenberg S.borel I (sourceSign ε) J)
    (k : I.compact.toOpenSubgroup) (h : KPExceptionalRaw.actualTorus F ζ hζ q) :
    denominator (KPExceptionalRaw.LocalField F q) (targetSign ε) (-s - 1/3) *
      normPower (KPExceptionalRaw.LocalField F q) (S.borel.coordinate h) (1/3) *
      ((centerEvaluate F ζ hζ q S.heisenberg S.borel I J ε p
        (evaluationUnit (KPExceptionalRaw.LocalField F q) ε s) φ).val.val k).val (S.borel.weyl h) =
    denominator (KPExceptionalRaw.LocalField F q) ε s *
      ((centerEvaluate F ζ hζ q S.heisenberg S.borel I J (targetSign ε) p'
        (evaluationUnit (KPExceptionalRaw.LocalField F q) (targetSign ε) (-s - 1/3))
        (actualWeightedLevelFlip F ζ hζ q S I E hE J hJ ε φ)).val.val k).val h := by
  let l : (centerCompactLevel F ζ hζ q S.heisenberg S.borel I (sourceSign ε) J →ₗ[ℂ]
      centerCompactLevel F ζ hζ q S.heisenberg S.borel I (targetSign ε) J) →ₗ[ℂ] ℂ :=
    { toFun := fun M => ((M φ).val.val k).val (S.borel.weyl h)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let l' : (centerCompactLevel F ζ hζ q S.heisenberg S.borel I (sourceSign (targetSign ε)) J →ₗ[ℂ]
      centerCompactLevel F ζ hζ q S.heisenberg S.borel I (targetSign (targetSign ε)) J) →ₗ[ℂ] ℂ :=
    { toFun := fun M => ((M (actualWeightedLevelFlip F ζ hζ q S I E hE J hJ ε φ)).val.val k).val h
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let L : ℂ → ℂ := fun z =>
    denominator (KPExceptionalRaw.LocalField F q) (targetSign ε) (-z - 1/3) *
      normPower (KPExceptionalRaw.LocalField F q) (S.borel.coordinate h) (1/3) *
      l (centerEvaluate F ζ hζ q S.heisenberg S.borel I J ε p
        (evaluationUnit (KPExceptionalRaw.LocalField F q) ε z))
  let R : ℂ → ℂ := fun z =>
    denominator (KPExceptionalRaw.LocalField F q) ε z *
      l' (centerEvaluate F ζ hζ q S.heisenberg S.borel I J (targetSign ε) p'
        (evaluationUnit (KPExceptionalRaw.LocalField F q) (targetSign ε) (-z - 1/3)))
  have hflip (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => -w - 1/3) z := by fun_prop
  have hL : AnalyticOnNhd ℂ L Set.univ := by
    intro z _
    have hden := (denominator_analytic F q (targetSign ε) (-z - 1/3)).comp
      (f := fun w : ℂ => -w - 1/3) (hflip z)
    have hev : AnalyticAt ℂ (fun w => l (centerEvaluate F ζ hζ q S.heisenberg S.borel I J ε p
        (evaluationUnit (KPExceptionalRaw.LocalField F q) ε w))) z := by
      unfold centerEvaluate
      exact scalar_laurent_analytic p l
        (evaluationUnit (KPExceptionalRaw.LocalField F q) ε) z (evaluation_analytic F q ε z)
    change AnalyticAt ℂ (fun w => denominator (KPExceptionalRaw.LocalField F q) (targetSign ε) (-w - 1/3) *
      normPower (KPExceptionalRaw.LocalField F q) (S.borel.coordinate h) (1/3) *
      l (centerEvaluate F ζ hζ q S.heisenberg S.borel I J ε p
        (evaluationUnit (KPExceptionalRaw.LocalField F q) ε w))) z
    exact (hden.mul analyticAt_const).mul hev
  have hR : AnalyticOnNhd ℂ R Set.univ := by
    intro z _
    have hev : AnalyticAt ℂ (fun w => l' (centerEvaluate F ζ hζ q S.heisenberg S.borel I J (targetSign ε) p'
        (evaluationUnit (KPExceptionalRaw.LocalField F q) (targetSign ε) (-w - 1/3)))) z := by
      unfold centerEvaluate
      exact scalar_laurent_analytic p' l'
        (fun w => evaluationUnit (KPExceptionalRaw.LocalField F q) (targetSign ε) (-w - 1/3)) z
        ((evaluation_analytic F q (targetSign ε) (-z - 1/3)).comp
          (f := fun w : ℂ => -w - 1/3) (hflip z))
    change AnalyticAt ℂ (fun w => denominator (KPExceptionalRaw.LocalField F q) ε w *
      l' (centerEvaluate F ζ hζ q S.heisenberg S.borel I J (targetSign ε) p'
        (evaluationUnit (KPExceptionalRaw.LocalField F q) (targetSign ε) (-w - 1/3)))) z
    exact (denominator_analytic F q ε z).mul hev
  have hch (z : ℂ) (hz : convergenceHalfPlane ε z) : L z = R z :=
    actual_weighted_numerator_chamber F ζ hζ q S I E hE J hJ μ ε p p' hp hp' z hz φ k h
  let z₀ : ℂ := if ε = .plus then 0 else -1
  have hev : L =ᶠ[nhds z₀] R := by
    have hn : ∀ᶠ z : ℂ in nhds z₀, convergenceHalfPlane ε z := by
      cases ε
      · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num [z₀])
      · exact (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by norm_num [z₀])
    filter_upwards [hn] with z hz
    exact hch z hz
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_univ
    (Set.mem_univ z₀) hev (Set.mem_univ s)

end
end DedekindZetaZeroFree.KPActualResidueSources

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ReverseRegulatorSpecialization
section






namespace DedekindZetaZeroFree.KPRankOneReverseRegulatorSpecialization

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison
open KPRankOneReverseRegulatorShells

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
variable {H₀ D : Type} [Group H₀] [TopologicalSpace H₀] [IsTopologicalGroup H₀]
  [CommGroup D] [Finite D] [DecidableEq D]
variable (T : LocalHeisenbergData H₀ D)
variable (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
variable (P : Polarization T)
variable [MeasurableSpace (LocalField F q)] [BorelSpace (LocalField F q)]

def IsShellExpansion (I : IwasawaData A) (μ : Measure (LocalField F q))
    (J : CenterStandardFamily F ζ hζ q T A I μ) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (p : H₀ → ShellNumerator) : Prop :=
  ∀ (r : ℂˣ), IsRegular F q r → ∀ lam : ℂ, ConvergenceRegion F q r lam →
    ∀ h : H₀,
      H F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r lam h =
        evaluateNumerator (p h) r (Q F q lam) /
          shellDenominator F q r (Q F q lam)

def actualDoubleCoefficient (I : IwasawaData A) (μ : Measure (LocalField F q))
    (J : CenterStandardFamily F ζ hζ q T A I μ) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (r : ℂˣ) (h : H₀) : ℂ :=
  ((J.op .minus (additiveParameter F q r)
    (forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r)).val
      (openCoordinate F ζ hζ q 0)).val h

 def Good {K L : Type} [Field K] [Field L] (f : K →+* L) (a : L) (x : RatFunc K) (b : L) : Prop :=
  Polynomial.eval₂ f a x.denom ≠ 0 ∧ RatFunc.eval f a x = b
variable {K L : Type} [Field K] [Field L] {f : K →+* L} {a : L}
private lemma good_C (c : K) : Good f a (RatFunc.C c) (f c) := by
  simp [Good]
private lemma good_X : Good f a (RatFunc.X : RatFunc K) a := by
  simp [Good]
private lemma good_mul {x y : RatFunc K} {b c : L} (hx : Good f a x b) (hy : Good f a y c) :
    Good f a (x*y) (b*c) := by
  refine ⟨?_, by rw [RatFunc.eval_mul f a hx.1 hy.1, hx.2, hy.2]⟩
  intro h
  have h' := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f a (RatFunc.denom_mul_dvd x y) h
  rw [Polynomial.eval₂_mul] at h'
  exact (mul_ne_zero hx.1 hy.1) h'
private lemma good_add {x y : RatFunc K} {b c : L} (hx : Good f a x b) (hy : Good f a y c) :
    Good f a (x+y) (b+c) := by
  refine ⟨?_, by rw [RatFunc.eval_add f a hx.1 hy.1, hx.2, hy.2]⟩
  intro h
  have h' := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f a (RatFunc.denom_add_dvd x y) h
  rw [Polynomial.eval₂_mul] at h'
  exact (mul_ne_zero hx.1 hy.1) h'
private lemma good_neg {x : RatFunc K} {b : L} (hx : Good f a x b) : Good f a (-x) (-b) := by
  simpa using good_mul (good_C (f := f) (a := a) (-1)) hx
private lemma good_sub {x y : RatFunc K} {b c : L} (hx : Good f a x b) (hy : Good f a y c) :
    Good f a (x-y) (b-c) := by
  simpa [sub_eq_add_neg] using good_add hx (good_neg hy)
private lemma good_one : Good f a (1 : RatFunc K) 1 := by
  simpa using good_C (f := f) (a := a) 1
private lemma good_zero : Good f a (0 : RatFunc K) 0 := by
  simpa using good_C (f := f) (a := a) 0
private lemma good_inv {x : RatFunc K} {b : L} (hx : Good f a x b) (hb : b ≠ 0) :
    Good f a x⁻¹ b⁻¹ := by
  have hnum : Polynomial.eval₂ f a x.num ≠ 0 := by
    intro h
    have : b = 0 := by rw [← hx.2, RatFunc.eval, h, zero_div]
    exact hb this
  have hxn : x ≠ 0 := by
    intro h; subst x; simpa using hnum
  have hi : Polynomial.eval₂ f a x⁻¹.denom ≠ 0 := by
    intro h
    exact hnum (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f a (RatFunc.denom_inv_dvd x) h)
  refine ⟨hi, ?_⟩
  have hm := good_mul hx (show Good f a x⁻¹ (RatFunc.eval f a x⁻¹) from ⟨hi, rfl⟩)
  have he : b * RatFunc.eval f a x⁻¹ = 1 := by
    rw [← hm.2, mul_inv_cancel₀ hxn, RatFunc.eval_one]
  apply (mul_left_cancel₀ hb)
  rw [he, mul_inv_cancel₀ hb]
private lemma good_div {x y : RatFunc K} {b c : L} (hx : Good f a x b) (hy : Good f a y c) (hc : c ≠ 0) :
    Good f a (x/y) (b/c) := by
  simpa [div_eq_mul_inv] using good_mul hx (good_inv hy hc)
private lemma good_pow {x : RatFunc K} {b : L} (hx : Good f a x b) (n : ℕ) :
    Good f a (x^n) (b^n) := by
  induction n with
  | zero => simpa using (good_one (f := f) (a := a))
  | succ n hn => simpa [pow_succ] using good_mul hn hx
private lemma good_zpow {x : RatFunc K} {b : L} (hx : Good f a x b) (hb : b ≠ 0) (n : ℤ) :
    Good f a (x^n) (b^n) := by
  cases n with
  | ofNat n => simpa using good_pow hx n
  | negSucc n => simpa [zpow_negSucc] using good_inv (good_pow hx (n+1)) (pow_ne_zero _ hb)
private lemma good_sum {ι : Type*} (s : Finset ι) (x : ι → RatFunc K) (b : ι → L)
    (h : ∀ i ∈ s, Good f a (x i) (b i)) : Good f a (∑ i ∈ s, x i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (good_zero (f := f) (a := a))
  | @insert i s hi hs =>
    simp only [Finset.sum_insert hi]
    exact good_add (h i (Finset.mem_insert_self _ _)) (hs fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem good_restriction (p : ShellNumerator) (r : ℂˣ)
    (hd : shellDenominator F q (r : ℂ) 1 ≠ 0) :
    Good (RingHom.id ℂ) (r : ℂ) (restrictionAtOne F q p)
      (evaluateNumerator p r 1 / shellDenominator F q r 1) := by
  have hq : (residueCardinality (LocalField F q) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField
      (ValuativeRel.valuation (LocalField F q)).integer)).ne'
  have ht : t F q (r : ℂ) ≠ 0 := mul_ne_zero (inv_ne_zero hq) (pow_ne_zero _ r.ne_zero)
  have hn : Good (RingHom.id ℂ) (r : ℂ)
      (p.sum (fun ij c => RatFunc.C c * (RatFunc.X : Rr)^ij.1))
      (evaluateNumerator p r 1) := by
    classical
    simp only [evaluateNumerator, one_zpow, mul_one, Finsupp.sum]
    apply good_sum
    intro ij hij
    exact good_mul (good_C _) (good_zpow good_X r.ne_zero _)
  have hT : Good (RingHom.id ℂ) (r : ℂ)
      (RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ * (RatFunc.X : Rr)^6)
      (t F q (r : ℂ)) := good_mul (good_C _) (good_pow good_X _)
  have hD := good_mul (good_mul (good_sub good_one hT)
    (good_sub good_one (good_inv hT ht)))
    (good_sub good_one (good_C ((residueCardinality (LocalField F q) : ℂ)^(-3 : ℤ))))
  rw [restrictionAtOne_eq]
  simpa only [shellDenominator, one_pow, one_zpow, mul_one, RingHom.id_apply] using good_div hn hD (by simpa only [shellDenominator, one_pow, one_zpow, mul_one, RingHom.id_apply] using hd)

theorem restriction_regular (p : ShellNumerator) (r : ℂˣ)
    (hr : IsRegular F q r) :
    Polynomial.eval (r : ℂ) (RatFunc.denom (restrictionAtOne F q p)) ≠ 0 := by
  have hq : (1 : ℝ) < residueCardinality (LocalField F q) := by
    exact_mod_cast (Finite.one_lt_card (α := IsLocalRing.ResidueField
      (ValuativeRel.valuation (LocalField F q)).integer))
  have hq3 : (residueCardinality (LocalField F q) : ℂ)^3 ≠ 1 := by
    exact_mod_cast (one_lt_pow₀ hq (by decide : (3 : ℕ) ≠ 0)).ne'
  have ht : t F q (r : ℂ) ≠ 1 := by
    intro he
    exact hr (by rw [he]; exact sub_self 1)
  have hd : shellDenominator F q r 1 ≠ 0 := by
    simp only [shellDenominator, one_pow, one_zpow, mul_one]
    apply mul_ne_zero (mul_ne_zero hr _) _
    · exact sub_ne_zero.mpr (fun he => ht (inv_eq_one.mp he.symm))
    · simp only [zpow_neg, zpow_ofNat]
      exact sub_ne_zero.mpr (fun he => hq3 (inv_eq_one.mp he.symm))
  exact (good_restriction F q p r hd).1

end
end DedekindZetaZeroFree.KPRankOneReverseRegulatorSpecialization

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.LocalResidueUnitHaarIntegral
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteral
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
variable [Fintype (RawResidue F q)]

theorem uniformizer_integer_irreducible (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ p : KPTameCompact.O F q, Irreducible p ∧ (p : LocalField F q) = π := by
  let K := LocalField F q
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have hxle : valuation K (π : K) ≤ 1 := by
    apply e.toOrderIso.le_iff_le.mp
    change e (valuation K (π : K)) ≤ e 1
    rw [hπ, map_one, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (by decide)
  let p : KPTameCompact.O F q := ⟨(π : K), hxle⟩
  have hspan : IsLocalRing.maximalIdeal (KPTameCompact.O F q) = Ideal.span {p} := by
    ext y
    change y ∈ IsLocalRing.maximalIdeal (KPTameCompact.O F q) ↔
      y ∈ (Ideal.span {p} : Set (KPTameCompact.O F q))
    rw [Valuation.integer.coe_span_singleton_eq_setOfPred_le_v_coe]
    change ¬IsUnit y ↔ valuation K (y : K) ≤ valuation K (π : K)
    rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    rw [← e.toOrderIso.lt_iff_lt, ← e.toOrderIso.le_iff_le]
    change e (valuation K (y : K)) < e 1 ↔
      e (valuation K (y : K)) ≤ e (valuation K (π : K))
    rw [map_one, hπ]
    by_cases hy : e (valuation K (y : K)) = 0
    · rw [hy]; simp
    · rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp,
        WithZero.exp_le_exp]
      omega
  refine ⟨p, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal p ?_ hspan, rfl⟩
  intro H
  exact π.ne_zero (congrArg Subtype.val H)

include hμ in

theorem actual_residue_unit_haar_integral
    (π : KPTameCompact.O F q) (hπ : Irreducible π)
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) (hψ : Continuous ψ)
    (κ : MulChar (RawResidue F q) ℂ)
    (ψbar : AddChar (RawResidue F q) ℂ)
    (hbar : ∀ u : KPTameCompact.O F q,
      ψbar (IsLocalRing.residue (KPTameCompact.O F q) u) =
        (ψ (Multiplicative.ofAdd ((u : LocalField F q) / (π : LocalField F q))) : ℂ))
    (j : ZMod 3) :
    (∫ x in KPTameGauss.integerUnitShell (LocalField F q),
      KPTameGauss.residueShellIntegrand κ
        (AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp ψ)) π j x ∂μ) =
      KPTameGauss.cubicGaussSum κ ψbar j /
        (residueCardinality (LocalField F q) : ℂ) := by
  have hcont : Continuous
      (AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp ψ)) := by
    change Continuous (fun x : LocalField F q => (ψ (Multiplicative.ofAdd x) : ℂ))
    exact Units.continuous_val.comp hψ
  simpa only [residueCardinality, Nat.card_eq_fintype_card] using
    KPTameGauss.additive_haar_shell_integral μ hμ π hπ κ
      (AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp ψ)) hcont ψbar hbar j

end DedekindZetaZeroFree.KPTameTransposeLiteral

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.WeightedBruhatEvaluation
section










section
noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeUnitNumeratorReduction

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates
open KPTameTransposeLiteral KPRankOneShellContinuation

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))

variable (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (ξ : (valuation (LocalField F q)).integer) (hξ : IsPrimitiveRoot ξ 3)

theorem eventual_deformed_minusTest_bruhat_values
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (a : ActualCover F ζ hζ q)
      (f : scalarSections F ζ hζ q S P hP .minus),
      IsMinusTest F ζ hζ q S P hP a m f → ∀ s : ℂ,
      (∀ (b : BL F ζ hζ q S P) (k : ActualCover F ζ hζ q),
        k ∈ splitCongruenceSet F ζ hζ q m →
        let g := b * a * k * KPPGLLocalCover.W F ζ hζ (Sum.inr q)
        ((deformedTest F ζ hζ q S P hP f s).val g).val 1 =
          normPower (LocalField F q)
            (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g)))
            (sourceParameter .minus s) * chi F ζ hζ q S P hP .minus b) ∧
      (∀ g : ActualCover F ζ hζ q,
        g ∉ testSupport F ζ hζ q S P a m →
        ((deformedTest F ζ hζ q S P hP f s).val g).val 1 = 0) := by
  obtain ⟨M, hM⟩ :=
    KPTameJacquetBruhatTests.BruhatGeometry.eventually_actual_raw_bruhat_geometry
      F ζ hζ q S P hP htame π hπ .minus
  refine ⟨M, fun m hm a f hf s => ?_⟩
  obtain ⟨K, hK, _, hn, _⟩ := hM m hm
  have hw : (KPPGLLocalCover.W F ζ hζ (Sum.inr q))⁻¹ =
      KPPGLLocalCover.W F ζ hζ (Sum.inr q) :=
    inv_eq_of_mul_eq_one_right (by
      simpa only [pow_two] using KPPGLLocalCover.W_sq F ζ hζ (Sum.inr q))
  have hcoord : ∀ ε v g, (scalarCoordinateEquiv F ζ hζ q S P hP ε v).val g =
      (v.val g).val 1 := fun _ _ _ => rfl
  constructor
  · intro b k hk
    have hkK : k ∈ K := by
      change k ∈ (K : Set (ActualCover F ζ hζ q))
      rwa [hK]
    have hk' := (hn k).mp hkK
    change _ ∈ (K : Set (ActualCover F ζ hζ q)) at hk'
    rw [hK, hw] at hk'
    have hh := KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation.deformedTest_bruhat_scalar_value
      F ζ hζ q S P hP (scalarCoordinateEquiv F ζ hζ q S P hP) hcoord
      a m f hf b k (by
        simpa only [hw, KPTameJacquetBruhatTests.Raw.splitCongruenceSet,
          KPTameJacquetTestDuality.splitCongruenceSet] using hk') s
    exact hh
  · intro g hg
    have hz : f.val g = 0 := by
      by_contra h
      exact hg (hf.2.1 h)
    have hh := KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation.deformedTest_scalar_value
      F ζ hζ q S P hP (scalarCoordinateEquiv F ζ hζ q S P hP) hcoord f s g
    change ((deformedTest F ζ hζ q S P hP f s).val g).val 1 = _ at hh
    rw [hh, hz, mul_zero]

end DedekindZetaZeroFree.KPTameTransposeUnitNumeratorReduction

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Tame.DeformedBruhatTestScalarFormula
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeBaseChart

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates KPRankOneShellContinuation
open KPTameTransposeLiteral

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)

def chartDeformedScalar (a : ActualCover F ζ hζ q) (m : ℕ) (s : ℂ)
    (g : ActualCover F ζ hζ q) : ℂ :=
  if hg : g ∈ testSupport F ζ hζ q S P a m then
    normPower (LocalField F q)
      (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g)))
      (sourceParameter .minus s) *
        chi F ζ hζ q S P hP .minus (Classical.choose hg)
  else 0

def baseChartChamberIntegral (μ : Measure (LocalField F q))
    (π : (LocalField F q)ˣ) (m : ℕ) (s : ℂ) : ℂ :=
  ∫ x in lowShell F q, ∫ u : LocalField F q,
    chartDeformedScalar F ζ hζ q S P hP
      (diagonalLift F ζ hζ q π (0, 0)) m s
      (kernelW (LocalField F q) S.borel .minus *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
        (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)) ∂μ ∂μ

theorem eventual_minusTest_eq_chartDeformedScalar
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (a : ActualCover F ζ hζ q)
      (f : scalarSections F ζ hζ q S P hP .minus),
      IsMinusTest F ζ hζ q S P hP a m f → ∀ (s : ℂ) (g : ActualCover F ζ hζ q),
      ((deformedTest F ζ hζ q S P hP f s).val g).val 1 =
        chartDeformedScalar F ζ hζ q S P hP a m s g := by
  obtain ⟨M, hM⟩ :=
    KPTameTransposeUnitNumeratorReduction.eventual_deformed_minusTest_bruhat_values
      F ζ hζ q S P hP htame π hπ
  refine ⟨M, fun m hm a f hf s g => ?_⟩
  obtain ⟨hv, hz⟩ := hM m hm a f hf s
  by_cases hg : g ∈ testSupport F ζ hζ q S P a m
  · rw [chartDeformedScalar, dif_pos hg]
    set b : BL F ζ hζ q S P := Classical.choose hg with hb
    set k : ActualCover F ζ hζ q := Classical.choose (Classical.choose_spec hg) with hk
    obtain ⟨hkmem, hgeq⟩ := Classical.choose_spec (Classical.choose_spec hg)
    have hv' := hv b k hkmem
    rw [← hgeq] at hv'
    exact hv'
  · rw [chartDeformedScalar, dif_neg hg]
    exact hz g hg

end DedekindZetaZeroFree.KPTameTransposeBaseChart

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.DavenportHasse.PolynomialWeights
section






open Polynomial

namespace DavenportHasse

noncomputable section
open scoped Classical

variable {k : Type*} [Field k] [Fintype k]

def monicOfCoeffs (d : ℕ) (c : Fin d → k) : k[X] :=
  X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)

def wt (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (f : k[X]) : ℂ :=
  χ ((-1) ^ f.natDegree * f.coeff 0) * ψ (-f.nextCoeff)

def a (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (d : ℕ) : ℂ :=
  ∑ c : Fin d → k, wt χ ψ (monicOfCoeffs d c)

def b (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (m : ℕ) : ℂ :=
  ∑ d ∈ m.divisors, ∑ c : Fin d → k,
    if Irreducible (monicOfCoeffs d c) then (d : ℂ) * wt χ ψ (monicOfCoeffs d c) ^ (m / d) else 0

end

end DavenportHasse

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.DavenportHasse.WeightedMonicPolynomials
section






open Polynomial

namespace DavenportHasse.PolyPart

open scoped Classical

set_option linter.unusedSectionVars false

variable {k : Type*} [Field k] [Fintype k]

lemma sum_lt (d : ℕ) (c : Fin d → k) :
    (∑ i : Fin d, C (c i) * X ^ (i : ℕ)).degree < (d : WithBot ℕ) := by
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun i _ => ?_
  exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 i.2)

lemma moc_monic (d : ℕ) (c : Fin d → k) : (monicOfCoeffs d c).Monic :=
  monic_X_pow_add (sum_lt d c)

lemma moc_natDegree (d : ℕ) (c : Fin d → k) : (monicOfCoeffs d c).natDegree = d := by
  unfold monicOfCoeffs
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact sum_lt d c

lemma moc_coeff (d : ℕ) (c : Fin d → k) (i : Fin d) :
    (monicOfCoeffs d c).coeff i = c i := by
  unfold monicOfCoeffs
  rw [coeff_add, coeff_X_pow, finsetSum_coeff, Fintype.sum_eq_single i]
  · simp [i.2.ne]
  · intro j hj
    simp only [coeff_C_mul_X_pow, ite_eq_right_iff]
    exact fun h => absurd (Fin.ext h.symm) hj

lemma moc_of_monic {P : k[X]} (hP : P.Monic) :
    monicOfCoeffs P.natDegree (fun i => P.coeff i) = P := by
  conv_rhs => rw [hP.as_sum]
  unfold monicOfCoeffs
  rw [Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i)]

lemma moc_injective (d : ℕ) : Function.Injective (monicOfCoeffs (k := k) d) := by
  intro c c' h
  funext i
  rw [← moc_coeff d c i, ← moc_coeff d c' i, h]

noncomputable def Mon (k : Type*) [Field k] [Fintype k] (d : ℕ) : Finset k[X] :=
  (Finset.univ : Finset (Fin d → k)).image (monicOfCoeffs d)

lemma mem_Mon {d : ℕ} {f : k[X]} : f ∈ Mon k d ↔ f.Monic ∧ f.natDegree = d := by
  unfold Mon
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, -, rfl⟩
    exact ⟨moc_monic d c, moc_natDegree d c⟩
  · rintro ⟨hm, rfl⟩
    exact ⟨_, Finset.mem_univ _, moc_of_monic hm⟩

lemma sum_Mon {M : Type*} [AddCommMonoid M] (d : ℕ) (F : k[X] → M) :
    ∑ c : Fin d → k, F (monicOfCoeffs d c) = ∑ f ∈ Mon k d, F f := by
  unfold Mon
  rw [Finset.sum_image fun x _ y _ h => moc_injective d h]

variable (χ : MulChar k ℂ) (ψ : AddChar k ℂ)

lemma wt_mul {f g : k[X]} (hf : f.Monic) (hg : g.Monic) :
    wt χ ψ (f * g) = wt χ ψ f * wt χ ψ g := by
  unfold wt
  rw [hf.natDegree_mul hg, mul_coeff_zero, hf.nextCoeff_mul hg, neg_add,
    AddChar.map_add_eq_mul, pow_add,
    show (-1 : k) ^ f.natDegree * (-1) ^ g.natDegree * (f.coeff 0 * g.coeff 0) =
      ((-1) ^ f.natDegree * f.coeff 0) * ((-1) ^ g.natDegree * g.coeff 0) by ring, map_mul]
  ring

lemma wt_one : wt χ ψ (1 : k[X]) = 1 := by
  simp [wt, nextCoeff]

lemma wt_pow {f : k[X]} (hf : f.Monic) (j : ℕ) : wt χ ψ (f ^ j) = wt χ ψ f ^ j := by
  induction j with
  | zero => simp [wt_one]
  | succ j ih => rw [pow_succ, wt_mul χ ψ (hf.pow j) hf, ih, pow_succ]

lemma a_zero : a χ ψ 0 = 1 := by
  simp [a, monicOfCoeffs, wt_one]

lemma a_one : a χ ψ 1 = gaussSum χ ψ := by
  unfold a gaussSum
  refine Fintype.sum_equiv ((Equiv.funUnique (Fin 1) k).trans (Equiv.neg k)) _ _ fun c => ?_
  have h : monicOfCoeffs 1 c = X + C (c 0) := by simp [monicOfCoeffs]
  simp [h, wt, nextCoeff_X_add_C]

lemma a_eq_zero (hψ : ∃ x : k, ψ x ≠ 1) {d : ℕ} (hd : 2 ≤ d) : a χ ψ d = 0 := by
  obtain ⟨t, ht⟩ := hψ
  have hd0 : 0 < d := by omega
  set i : Fin d := ⟨d - 1, by omega⟩
  set i0 : Fin d := ⟨0, hd0⟩
  have hne : i0 ≠ i := by simp [i0, i, Fin.ext_iff]; omega
  have hw : ∀ c : Fin d → k,
      wt χ ψ (monicOfCoeffs d c) = χ ((-1) ^ d * c i0) * ψ (-c i) := by
    intro c
    unfold wt
    rw [moc_natDegree, nextCoeff_of_natDegree_pos (by rw [moc_natDegree]; exact hd0),
      moc_natDegree]
    have h0 := moc_coeff d c i0
    have h1 := moc_coeff d c i
    simp only [i0, i] at h0 h1 ⊢
    rw [h0, h1]
  unfold a
  simp_rw [hw]
  set S := ∑ c : Fin d → k, χ ((-1) ^ d * c i0) * ψ (-c i)
  have hS : S = ψ t * S := by
    have := Fintype.sum_equiv (Equiv.addRight (Pi.single i (-t) : Fin d → k))
      (fun c => χ ((-1) ^ d * (c + (Pi.single i (-t) : Fin d → k)) i0) *
        ψ (-(c + (Pi.single i (-t) : Fin d → k)) i))
      (fun c => χ ((-1) ^ d * c i0) * ψ (-c i)) (fun c => rfl)
    refine this.symm.trans ?_
    simp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero, neg_add,
      neg_neg, AddChar.map_add_eq_mul]
    ring
  have h1 : (1 - ψ t) * S = 0 := by rw [sub_mul, one_mul, ← hS, sub_self]
  rcases mul_eq_zero.1 h1 with h | h
  · exact absurd (sub_eq_zero.1 h).symm ht
  · exact h

end DavenportHasse.PolyPart

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.DavenportHasse.ExtensionFieldCharacterSum
section






open Polynomial IntermediateField

namespace DavenportHasse

open scoped Classical

variable {k : Type*} [Field k] [Fintype k]

omit [Fintype k] in
lemma degree_sum_lt (d : ℕ) (c : Fin d → k) :
    (∑ i : Fin d, C (c i) * X ^ (i : ℕ)).degree < (d : WithBot ℕ) := by
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun i _ => ?_
  exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 i.2)

omit [Fintype k] in
lemma monicOfCoeffs_monic (d : ℕ) (c : Fin d → k) : (monicOfCoeffs d c).Monic :=
  monic_X_pow_add (degree_sum_lt d c)

omit [Fintype k] in
lemma monicOfCoeffs_natDegree (d : ℕ) (c : Fin d → k) : (monicOfCoeffs d c).natDegree = d := by
  unfold monicOfCoeffs
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact degree_sum_lt d c

omit [Fintype k] in
lemma monicOfCoeffs_coeff (d : ℕ) (c : Fin d → k) (i : Fin d) :
    (monicOfCoeffs d c).coeff i = c i := by
  unfold monicOfCoeffs
  rw [coeff_add, coeff_X_pow, finsetSum_coeff, Fintype.sum_eq_single i]
  · simp [i.2.ne]
  · intro j hj
    have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
    simp [this]

omit [Fintype k] in
lemma monicOfCoeffs_eq_iff {P : k[X]} (hP : P.Monic) (d : ℕ) (c : Fin d → k) :
    monicOfCoeffs d c = P ↔ P.natDegree = d ∧ c = fun i : Fin d => P.coeff i := by
  constructor
  · rintro rfl
    exact ⟨monicOfCoeffs_natDegree d c, funext fun i => (monicOfCoeffs_coeff d c i).symm⟩
  · rintro ⟨rfl, rfl⟩
    conv_rhs => rw [hP.as_sum]
    unfold monicOfCoeffs
    rw [Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i)]

variable (E : Type*) [Field E] [Fintype E] [Algebra k E]

lemma card_minpoly_eq {P : k[X]} (hP : P.Monic) (hirr : Irreducible P)
    (hdvd : P.natDegree ∣ Module.finrank k E) :
    (Finset.univ.filter fun α : E => minpoly k α = P).card = P.natDegree := by
  have : Fact (Irreducible P) := ⟨hirr⟩
  have hK : Module.finrank k (AdjoinRoot P) = P.natDegree :=
    (AdjoinRoot.powerBasis hirr.ne_zero).finrank
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := k) (K := AdjoinRoot P) (L := E)
    (hK ▸ hdvd)
  have hroot : aeval (f (AdjoinRoot.root P)) P = 0 := by
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hmin : P = minpoly k (f (AdjoinRoot.root P)) :=
    minpoly.eq_of_irreducible_of_monic hirr hroot hP
  have hsplit : Splits (P.map (algebraMap k E)) := by
    rw [hmin]; exact Normal.splits inferInstance _
  have hsep : P.Separable := PerfectField.separable_of_irreducible hirr
  rw [← card_rootSet_eq_natDegree hsep hsplit, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun α => ?_)
  rw [mem_rootSet_of_ne hirr.ne_zero]
  constructor
  · rintro rfl; exact minpoly.aeval k α
  · intro h; exact (minpoly.eq_of_irreducible_of_monic hirr h hP).symm

omit [Fintype k] in
lemma norm_trace_eq (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (α : E) :
    χ (Algebra.norm k α) * ψ (Algebra.trace k E α) =
      wt χ ψ (minpoly k α) ^ (Module.finrank k E / (minpoly k α).natDegree) := by
  have hx : IsIntegral k α := .of_finite k α
  have hd : Module.finrank k k⟮α⟯ = (minpoly k α).natDegree := adjoin.finrank hx
  have hm : Module.finrank k E / (minpoly k α).natDegree = Module.finrank k⟮α⟯ E := by
    rw [← Module.finrank_mul_finrank k k⟮α⟯ E, hd,
      Nat.mul_div_cancel_left _ (minpoly.natDegree_pos hx)]
  rw [hm, Algebra.norm_eq_norm_adjoin, trace_eq_finrank_mul_minpoly_nextCoeff,
    ← adjoin.powerBasis_gen hx, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    adjoin.powerBasis_gen hx, minpoly_gen, adjoin.powerBasis_dim, wt, map_pow, ← nsmul_eq_mul,
    AddChar.map_nsmul_eq_pow, mul_pow]

lemma term_eq (χ : MulChar k ℂ) (ψ : AddChar k ℂ) {d : ℕ} (hd : d ∣ Module.finrank k E)
    (c : Fin d → k) :
    (if Irreducible (monicOfCoeffs d c) then
        (d : ℂ) * wt χ ψ (monicOfCoeffs d c) ^ (Module.finrank k E / d) else 0) =
      ∑ α : E, if minpoly k α = monicOfCoeffs d c then
        wt χ ψ (minpoly k α) ^ (Module.finrank k E / (minpoly k α).natDegree) else 0 := by
  split_ifs with hirr
  · rw [← Finset.sum_filter]
    have hdeg := monicOfCoeffs_natDegree d c
    rw [Finset.sum_congr rfl (g := fun _ => wt χ ψ (monicOfCoeffs d c) ^ (Module.finrank k E / d))
      (fun α hα => by rw [(Finset.mem_filter.1 hα).2, hdeg]), Finset.sum_const, nsmul_eq_mul,
      card_minpoly_eq E (monicOfCoeffs_monic d c) hirr (by rw [hdeg]; exact hd), hdeg]
  · refine (Finset.sum_eq_zero fun α _ => ?_).symm
    refine ite_eq_right_iff.2 fun h => ?_
    exact absurd (h ▸ minpoly.irreducible (.of_finite k α)) hirr

theorem sum_lifted_eq_b (E : Type*) [Field E] [Fintype E] [Algebra k E]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) :
    ∑ α : E, χ (Algebra.norm k α) * ψ (Algebra.trace k E α) = b χ ψ (Module.finrank k E) := by
  unfold b
  rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun c _ =>
    term_eq E χ ψ (Nat.dvd_of_mem_divisors hd) c]
  rw [Finset.sum_congr rfl fun d _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [norm_trace_eq]
  have hx : IsIntegral k α := .of_finite k α
  have hmon := minpoly.monic hx
  set P := minpoly k α
  simp_rw [eq_comm (a := P), monicOfCoeffs_eq_iff hmon]
  rw [Finset.sum_eq_single P.natDegree]
  · rw [Finset.sum_eq_single (fun i : Fin P.natDegree => P.coeff i)]
    · simp
    · intro c _ hc; simp [hc]
    · simp
  · intro d _ hd
    exact Finset.sum_eq_zero fun c _ => ite_eq_right_iff.2 fun h => absurd h.1.symm hd
  · intro h
    exfalso; apply h
    rw [Nat.mem_divisors]
    refine ⟨?_, Module.finrank_pos.ne'⟩
    rw [← adjoin.finrank hx, ← Module.finrank_mul_finrank k k⟮α⟯ E]
    exact dvd_mul_right _ _

end DavenportHasse

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.DavenportHasse.MonicPolynomialCounting
section






open Polynomial UniqueFactorizationMonoid

namespace DavenportHasse.PolyPart

open scoped Classical

set_option linter.unusedSectionVars false

variable {k : Type*} [Field k] [Fintype k]

lemma divisors_reindex {M : Type*} [AddCommMonoid M] (n : ℕ) (H : ℕ → ℕ → M) :
    ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ m.divisors, H d (m / d) =
      ∑ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, if d * j ≤ n then H d j else 0 := by
  simp_rw [← Nat.sum_divisorsAntidiagonal H]
  rw [← Finset.sum_product' (f := fun d j => if d * j ≤ n then H d j else 0),
    ← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 * x.2)
    (t := Finset.Icc 1 n)]
  · refine Finset.sum_congr rfl fun m hm => Finset.sum_congr ?_ fun _ _ => rfl
    rw [Finset.mem_Icc] at hm
    ext ⟨x, y⟩
    simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc]
    constructor
    · rintro ⟨rfl, -⟩
      have hx : x ≠ 0 := by rintro rfl; omega
      have hy : y ≠ 0 := by rintro rfl; omega
      have h1 : x ≤ x * y := Nat.le_mul_of_pos_right x (by omega)
      have h2 : y ≤ x * y := Nat.le_mul_of_pos_left y (by omega)
      omega
    · intro h
      omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx ⊢
    refine ⟨Nat.mul_pos (by omega) (by omega), hx.2⟩

noncomputable def MonLe (k : Type*) [Field k] [Fintype k] (n : ℕ) : Finset k[X] :=
  (Finset.Icc 1 n).biUnion (Mon k)

lemma sum_MonLe {M : Type*} [AddCommMonoid M] (n : ℕ) (G : k[X] → M) :
    ∑ d ∈ Finset.Icc 1 n, ∑ P ∈ Mon k d, G P = ∑ P ∈ MonLe k n, G P := by
  unfold MonLe
  rw [Finset.sum_biUnion]
  intro d _ e _ hde
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro P h1 h2
  exact hde ((mem_Mon.1 h1).2.symm.trans (mem_Mon.1 h2).2)

lemma mem_nf_monic {f P : k[X]} (h : P ∈ normalizedFactors f) : P.Monic := by
  have h0 : P ≠ 0 := (irreducible_of_normalized_factor P h).ne_zero
  rw [← normalize_eq_self_iff_monic h0]
  exact normalize_normalized_factor P h

lemma natDegree_eq_sum_count {f : k[X]} (hf : f.Monic) :
    ∑ P ∈ (normalizedFactors f).toFinset, (normalizedFactors f).count P * P.natDegree =
      f.natDegree := by
  have h := Finset.sum_multiset_map_count (normalizedFactors f) natDegree
  simp only [smul_eq_mul] at h
  rw [← h, ← natDegree_multiset_prod]
  · exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
      (prod_normalizedFactors hf.ne_zero))
  · intro h0
    exact (irreducible_of_normalized_factor _ h0).ne_zero rfl

lemma pow_dvd_iff_le_count {f P : k[X]} (hf : f.Monic) (hP : P ∈ normalizedFactors f) (j : ℕ) :
    P ^ j ∣ f ↔ j ≤ (normalizedFactors f).count P := by
  have hirr := irreducible_of_normalized_factor P hP
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hirr.ne_zero) hf.ne_zero,
    hirr.normalizedFactors_pow, normalize_normalized_factor P hP,
    Multiset.le_count_iff_replicate_le]

lemma core {f : k[X]} (hf : f.Monic) :
    ∑ d ∈ Finset.Icc 1 f.natDegree, ∑ j ∈ Finset.Icc 1 f.natDegree, ∑ P ∈ Mon k d,
      (if Irreducible P ∧ P ^ j ∣ f then d else 0) = f.natDegree := by
  set n := f.natDegree
  set NF := (normalizedFactors f).toFinset
  rw [Finset.sum_comm]
  have step : ∀ j ∈ Finset.Icc 1 n,
      ∑ d ∈ Finset.Icc 1 n, ∑ P ∈ Mon k d, (if Irreducible P ∧ P ^ j ∣ f then d else 0) =
        ∑ P ∈ NF, if P ^ j ∣ f then P.natDegree else 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun P hP =>
      (show (if Irreducible P ∧ P ^ j ∣ f then d else 0) =
        if Irreducible P ∧ P ^ j ∣ f then P.natDegree else 0 by rw [(mem_Mon.1 hP).2]),
      sum_MonLe]
    symm
    rw [Finset.sum_congr rfl fun P hP => (show (if P ^ j ∣ f then P.natDegree else 0) =
        if Irreducible P ∧ P ^ j ∣ f then P.natDegree else 0 by
      simp [irreducible_of_normalized_factor P (Multiset.mem_toFinset.1 hP)])]
    refine Finset.sum_subset ?_ ?_
    · intro P hP
      rw [Multiset.mem_toFinset] at hP
      have hirr := irreducible_of_normalized_factor P hP
      have hm := mem_nf_monic hP
      unfold MonLe
      rw [Finset.mem_biUnion]
      refine ⟨P.natDegree, ?_, mem_Mon.2 ⟨hm, rfl⟩⟩
      rw [Finset.mem_Icc]
      exact ⟨hirr.natDegree_pos, natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hP)
        hf.ne_zero⟩
    · intro P hP hPNF
      refine ite_eq_right_iff.2 fun ⟨hirr, hdvd⟩ => absurd ?_ hPNF
      unfold MonLe at hP
      obtain ⟨d, -, hd⟩ := Finset.mem_biUnion.1 hP
      have hm := (mem_Mon.1 hd).1
      obtain ⟨q, hq, hassoc⟩ := exists_mem_normalizedFactors_of_dvd hf.ne_zero hirr
        ((dvd_pow_self P (by omega)).trans hdvd)
      rw [eq_of_monic_of_associated hm (mem_nf_monic hq) hassoc]
      exact Multiset.mem_toFinset.2 hq
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  refine Eq.trans ?_ (natDegree_eq_sum_count hf)
  refine Finset.sum_congr rfl fun P hP => ?_
  have hP' := Multiset.mem_toFinset.1 hP
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  have : (Finset.Icc 1 n).filter (fun j => P ^ j ∣ f) =
      Finset.Icc 1 ((normalizedFactors f).count P) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, pow_dvd_iff_le_count hf hP']
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      have hd := natDegree_le_of_dvd ((pow_dvd_iff_le_count hf hP' j).2 h2) hf.ne_zero
      rw [natDegree_pow] at hd
      have := (irreducible_of_normalized_factor P hP').natDegree_pos
      nlinarith
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

end DavenportHasse.PolyPart

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.DavenportHasse.PrimePowerMultiplicationReindexing
section






open Polynomial

namespace DavenportHasse.PolyPart

open scoped Classical

variable {k : Type*} [Field k] [Fintype k]

theorem mul_reindex (χ : MulChar k ℂ) (ψ : AddChar k ℂ)
    {P : k[X]} (hP : P.Monic) (j n : ℕ) (hjn : j * P.natDegree ≤ n) :
    wt χ ψ P ^ j * a χ ψ (n - j * P.natDegree) =
      ∑ f ∈ Mon k n, if P ^ j ∣ f then wt χ ψ f else 0 := by
  have ha : a χ ψ (n - j * P.natDegree) =
      ∑ g ∈ Mon k (n - j * P.natDegree), wt χ ψ g := by
    simp only [a, sum_Mon]

  have hset : (Mon k (n - j * P.natDegree)).image (fun g => P ^ j * g) =
      (Mon k n).filter (fun f => P ^ j ∣ f) := by
    ext f
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hgm : g.Monic := (mem_Mon.1 hg).1
      have hgd : g.natDegree = n - j * P.natDegree := (mem_Mon.1 hg).2
      refine ⟨mem_Mon.2 ⟨(hP.pow j).mul hgm, ?_⟩, dvd_mul_right _ _⟩
      rw [(hP.pow j).natDegree_mul hgm, hP.natDegree_pow, hgd, Nat.add_sub_cancel' hjn]
    · rintro ⟨hf, hdvd⟩
      obtain ⟨g, rfl⟩ := hdvd
      have hfm : (P ^ j * g).Monic := (mem_Mon.1 hf).1
      have hgm : g.Monic := (hP.pow j).of_mul_monic_left hfm
      have hgd : g.natDegree = n - j * P.natDegree := by
        have h := (hP.pow j).natDegree_mul hgm
        rw [hP.natDegree_pow, (mem_Mon.1 hf).2] at h
        omega
      exact ⟨g, mem_Mon.2 ⟨hgm, hgd⟩, rfl⟩
  rw [ha, Finset.mul_sum]
  trans ∑ g ∈ Mon k (n - j * P.natDegree), wt χ ψ (P ^ j * g)
  · exact Finset.sum_congr rfl fun g hg => by
      rw [← wt_pow χ ψ hP j, ← wt_mul χ ψ (hP.pow j) (mem_Mon.1 hg).1]
  · rw [← Finset.sum_filter, ← hset,
      Finset.sum_image (fun g1 _ g2 _ h => mul_left_cancel₀ (hP.pow j).ne_zero h)]

end DavenportHasse.PolyPart

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.DavenportHasse.PolynomialDivisorSums
section






open Polynomial

namespace DavenportHasse.PolyPart

open scoped Classical

variable {k : Type*} [Field k] [Fintype k]

theorem convolution_reindexed (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, b χ ψ m * a χ ψ (n - m)) =
      ∑ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        if d * j ≤ n then
          (∑ P ∈ Mon k d,
            if Irreducible P then
              (d : ℂ) * wt χ ψ P ^ j * a χ ψ (n - d * j)
            else 0)
        else 0 := by
  calc
    _ = ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ m.divisors,
        ∑ P ∈ Mon k d, if Irreducible P then
          (d : ℂ) * wt χ ψ P ^ (m / d) * a χ ψ (n - d * (m / d))
        else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      unfold b
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.sum_mul, ← sum_Mon]
      have hdm : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      simp only [hdm, ite_mul, zero_mul]
    _ = _ := divisors_reindex n (fun d j =>
      ∑ P ∈ Mon k d, if Irreducible P then
        (d : ℂ) * wt χ ψ P ^ j * a χ ψ (n - d * j) else 0)

end DavenportHasse.PolyPart

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.DavenportHasse.WeightedVonMangoldtConvolution
section







open Polynomial

namespace DavenportHasse.PolyPart

open scoped Classical

variable {k : Type*} [Field k] [Fintype k]

theorem convolution (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (n : ℕ) :
    (n : ℂ) * a χ ψ n =
      ∑ m ∈ Finset.Icc 1 n, b χ ψ m * a χ ψ (n - m) := by
  symm
  rw [convolution_reindexed]
  trans ∑ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ P ∈ Mon k d,
    ∑ f ∈ Mon k n, if Irreducible P ∧ P ^ j ∣ f then (d : ℂ) * wt χ ψ f else 0
  · refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun j hj => ?_
    by_cases h : d * j ≤ n
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun P hP => ?_
      have hPm := (mem_Mon.1 hP).1
      have hPd := (mem_Mon.1 hP).2
      by_cases hirr : Irreducible P
      · rw [if_pos hirr, mul_assoc]
        have hr := mul_reindex χ ψ hPm j n (by simpa [hPd, Nat.mul_comm] using h)
        rw [hPd, Nat.mul_comm j d] at hr
        rw [hr, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f hf => ?_
        by_cases hv : P ^ j ∣ f <;> simp [hirr, hv]
      · simp [hirr]
    · rw [if_neg h]
      symm
      refine Finset.sum_eq_zero fun P hP => Finset.sum_eq_zero fun f hf => ?_
      have hnot : ¬ P ^ j ∣ f := by
        intro hv
        have hnd := natDegree_le_of_dvd hv (mem_Mon.1 hf).1.ne_zero
        rw [natDegree_pow, (mem_Mon.1 hP).2, (mem_Mon.1 hf).2] at hnd
        exact h (by simpa [Nat.mul_comm] using hnd)
      simp [hnot]
  · calc
      _ = ∑ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ f ∈ Mon k n,
          ∑ P ∈ Mon k d, if Irreducible P ∧ P ^ j ∣ f then (d : ℂ) * wt χ ψ f else 0 := by
        refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun j hj => ?_
        exact Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 n, ∑ f ∈ Mon k n, ∑ j ∈ Finset.Icc 1 n,
          ∑ P ∈ Mon k d, if Irreducible P ∧ P ^ j ∣ f then (d : ℂ) * wt χ ψ f else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        exact Finset.sum_comm
      _ = ∑ f ∈ Mon k n, ∑ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
          ∑ P ∈ Mon k d, if Irreducible P ∧ P ^ j ∣ f then (d : ℂ) * wt χ ψ f else 0 :=
        Finset.sum_comm
      _ = ∑ f ∈ Mon k n, (n : ℂ) * wt χ ψ f := by
        refine Finset.sum_congr rfl fun f hf => ?_
        have hc := core (mem_Mon.1 hf).1
        rw [(mem_Mon.1 hf).2] at hc
        have hcast : (∑ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ P ∈ Mon k d,
            if Irreducible P ∧ P ^ j ∣ f then (d : ℂ) else 0) = (n : ℂ) := by
          exact_mod_cast hc
        rw [← hcast, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun P hP => ?_
        split_ifs <;> simp
      _ = (n : ℂ) * a χ ψ n := by
        simp only [a, sum_Mon, Finset.mul_sum]

end DavenportHasse.PolyPart

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.DavenportHasse.IrreduciblePolynomialSum
section






namespace DavenportHasse

variable {k : Type*} [Field k] [Fintype k]

private lemma b_one (χ : MulChar k ℂ) (ψ : AddChar k ℂ) : b χ ψ 1 = gaussSum χ ψ := by
  have h := PolyPart.convolution χ ψ 1
  rw [Finset.Icc_self, Finset.sum_singleton] at h
  rw [PolyPart.a_one, PolyPart.a_zero] at h
  simp at h
  exact h.symm

private lemma b_step (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (hψ : ∃ x : k, ψ x ≠ 1)
    {n : ℕ} (hn : 2 ≤ n) : b χ ψ n = -gaussSum χ ψ * b χ ψ (n - 1) := by
  have hsum : (∑ m ∈ Finset.Icc 1 n, b χ ψ m * a χ ψ (n - m))
      = b χ ψ (n - 1) * a χ ψ 1 + b χ ψ n * a χ ψ 0 := by
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hzero : (∑ m ∈ Finset.Icc 1 (n - 2), b χ ψ m * a χ ψ (n - m)) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [PolyPart.a_eq_zero χ ψ hψ (show 2 ≤ n - m by omega), mul_zero]
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hzero]
    rw [show n - n = 0 by omega, show n - (n - 1) = 1 by omega]
    ring
  have h := PolyPart.convolution χ ψ n
  rw [PolyPart.a_eq_zero χ ψ hψ hn, mul_zero] at h
  rw [hsum, PolyPart.a_one, PolyPart.a_zero, mul_one] at h
  have key : b χ ψ (n - 1) * gaussSum χ ψ + b χ ψ n = 0 := h.symm
  rw [neg_mul, mul_comm (gaussSum χ ψ), eq_neg_iff_add_eq_zero, add_comm]
  exact key

theorem b_eq (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (hψ : ∃ x : k, ψ x ≠ 1) {m : ℕ} (hm : 0 < m) :
    b χ ψ m = -(-gaussSum χ ψ) ^ m := by
  have hb1 : b χ ψ 1 = gaussSum χ ψ := b_one χ ψ
  have hmain : ∀ n, 1 ≤ n → b χ ψ n = -(-gaussSum χ ψ) ^ n := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0; simpa using hb1
      · have hstep := b_step χ ψ hψ (n := k + 1) (by omega)
        rw [hstep, show k + 1 - 1 = k by omega, ih (by omega), pow_succ]
        ring
  exact hmain m hm

end DavenportHasse

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.DavenportHasse.LiftingFormula
section








namespace DedekindZetaZeroFree

theorem davenportHasse :
  ∀ (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (χE : MulChar E ℂ) (ψE : AddChar E ℂ),
    (∃ x : k, ψ x ≠ 1) →
    (∀ x : E, χE x = χ (Algebra.norm k x)) →
    (∀ x : E, ψE x = ψ (Algebra.trace k E x)) →
    gaussSum χE ψE = -(-gaussSum χ ψ) ^ Module.finrank k E := by
  intro k E _ _ _ _ _ χ ψ χE ψE hψ hχE hψE
  have hn : 0 < Module.finrank k E := Module.finrank_pos
  rw [← DavenportHasse.b_eq χ ψ hψ hn, ← DavenportHasse.sum_lifted_eq_b E χ ψ]
  simp only [gaussSum, hχE, hψE]

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.ResidueRowFourierTransform
section






namespace DedekindZetaZeroFree.FiniteTransform

noncomputable section
open scoped Classical

variable {K : Type*} [Field K]

abbrev Residue (R : Subring K) (a : R) := R ⧸ Ideal.span ({a} : Set R)

def residueMap (R : Subring K) (a : R) : R →+* Residue R a :=
  Ideal.Quotient.mk _

def ResidueLifts (R : Subring K) (a : R) :=
  {l : Residue R a → R // ∀ d, residueMap R a (l d) = d}

def canonicalLifts (R : Subring K) (a : R) : ResidueLifts R a :=
  ⟨Quotient.out, fun d => Quotient.out_eq d⟩

def exteriorNorm (R : Subring K) (a : R) : ℕ := Nat.card (Residue R a)

def IsTrivialOn (R : Subring K) (e : AddChar K ℂ) : Prop :=
  ∀ r : R, e (r : K) = 1

def IsPrimitiveAt (R : Subring K) (s : R) (e : AddChar K ℂ) : Prop :=
  ∀ k : R, residueMap R s k ≠ 0 →
    ∃ j : R, e ((k : K) * (j : K) / (s : K)) ≠ 1

def gaussSumWithLifts (R : Subring K) (s : R) [Fintype (Residue R s)]
    (χs : MulChar (Residue R s) ℂ) (e : AddChar K ℂ)
    (ds : ResidueLifts R s) (k : R) : ℂ :=
  ∑ d : Residue R s, χs d * e ((k : K) * (ds.val d : K) / (s : K))

def gaussSum (R : Subring K) (s : R) [Fintype (Residue R s)]
    (χs : MulChar (Residue R s) ℂ) (e : AddChar K ℂ) (k : R) : ℂ :=
  gaussSumWithLifts R s χs e (canonicalLifts R s) k

def finiteCoefficientWithLifts (R : Subring K) (s A h : R)
    [Fintype (Residue R s)] [Fintype (Residue R A)]
    (χs : MulChar (Residue R s) ℂ) (χA : MulChar (Residue R A) ℂ)
    (e : AddChar K ℂ) (ds : ResidueLifts R s) (vA : ResidueLifts R A) : ℂ :=
  ∑ d : Residue R s,
    if residueMap R s h = residueMap R s A * d then
      χs d * ∑ v : Residue R A, χA v *
        e (((h : K) - (A : K) * (ds.val d : K)) * (vA.val v : K) /
          ((s : K) * (A : K)))
    else 0

def finiteCoefficient (R : Subring K) (s A h : R)
    [Fintype (Residue R s)] [Fintype (Residue R A)]
    (χs : MulChar (Residue R s) ℂ) (χA : MulChar (Residue R A) ℂ)
    (e : AddChar K ℂ) : ℂ :=
  finiteCoefficientWithLifts R s A h χs χA e (canonicalLifts R s) (canonicalLifts R A)

def rowTransformWithLifts (R : Subring K) (s A h : R)
    [Fintype (Residue R s)] [Fintype (Residue R A)]
    [Fintype (Residue R (s * A))]
    (χs : MulChar (Residue R s) ℂ) (χA : MulChar (Residue R A) ℂ)
    (e : AddChar K ℂ) (ds : ResidueLifts R s) (msA : ResidueLifts R (s * A)) : ℂ :=
  ∑ m : Residue R (s * A),
    (Real.sqrt (exteriorNorm R s) : ℂ)⁻¹ *
      gaussSumWithLifts R s χs e ds (-msA.val m) *
      χA (residueMap R A (msA.val m)) *
      e ((h : K) * (msA.val m : K) / ((s : K) * (A : K)))

def rowTransform (R : Subring K) (s A h : R)
    [Fintype (Residue R s)] [Fintype (Residue R A)]
    [Fintype (Residue R (s * A))]
    (χs : MulChar (Residue R s) ℂ) (χA : MulChar (Residue R A) ℂ)
    (e : AddChar K ℂ) : ℂ :=
  rowTransformWithLifts R s A h χs χA e (canonicalLifts R s)
    (canonicalLifts R (s * A))

private theorem phase_eq (R : Subring K) (e : AddChar K ℂ)
    (he : IsTrivialOn R e) (x y : K) (r : R) (hr : x - y = (r : K)) :
    e x = e y := by
  have hx : x = y + (r : K) := by rw [← hr]; ring
  rw [hx, e.map_add_eq_mul, he r, mul_one]

private theorem residue_difference (R : Subring K) (a x y : R)
    (h : residueMap R a x = residueMap R a y) : ∃ r : R, x - y = a * r := by
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)

theorem linear_phase_eq (R : Subring K) (s : R) (hs : s ≠ 0)
    (e : AddChar K ℂ) (he : IsTrivialOn R e) (x y k : R)
    (h : residueMap R s x = residueMap R s y) :
    e ((k : K) * (x : K) / (s : K)) = e ((k : K) * (y : K) / (s : K)) := by
  obtain ⟨r, hr⟩ := residue_difference R s x y h
  have hs' : (s : K) ≠ 0 := by exact_mod_cast hs
  apply phase_eq R e he _ _ (k * r)
  have hr' : (x : K) - (y : K) = (s : K) * (r : K) := by exact_mod_cast hr
  push_cast
  rw [← sub_div, ← mul_sub, hr']
  field_simp
  <;> ring

private theorem double_phase_eq (R : Subring K) (s A h x y v w : R)
    (hs : s ≠ 0) (hA : A ≠ 0) (e : AddChar K ℂ) (he : IsTrivialOn R e)
    (hxy : residueMap R s x = residueMap R s y)
    (hvw : residueMap R A v = residueMap R A w)
    (hc : residueMap R s h = residueMap R s A * residueMap R s y) :
    e (((h : K) - (A : K) * (x : K)) * (v : K) / ((s : K) * (A : K))) =
      e (((h : K) - (A : K) * (y : K)) * (w : K) / ((s : K) * (A : K))) := by
  obtain ⟨r, hr⟩ := residue_difference R s x y hxy
  obtain ⟨t, ht⟩ := residue_difference R A v w hvw
  obtain ⟨b, hb⟩ := residue_difference R s h (A * y) (by simpa using hc)
  have hs' : (s : K) ≠ 0 := by exact_mod_cast hs
  have hA' : (A : K) ≠ 0 := by exact_mod_cast hA
  have hr' : (x : K) - (y : K) = (s : K) * (r : K) := by exact_mod_cast hr
  have ht' : (v : K) - (w : K) = (A : K) * (t : K) := by exact_mod_cast ht
  have hb' : (h : K) - (A : K) * (y : K) = (s : K) * (b : K) := by exact_mod_cast hb
  apply phase_eq R e he _ _ (b * t - r * v)
  push_cast
  have hx : (x : K) = (y : K) + (s : K) * (r : K) := by linear_combination hr'
  have hv : (v : K) = (w : K) + (A : K) * (t : K) := by linear_combination ht'
  have hh : (h : K) = (A : K) * (y : K) + (s : K) * (b : K) := by linear_combination hb'
  rw [← sub_div, hx, hv, hh]
  field_simp
  <;> ring

theorem finiteCoefficient_lifts_independent (R : Subring K) (s A h : R)
    (hs : s ≠ 0) (hA : A ≠ 0)
    [Fintype (Residue R s)] [Fintype (Residue R A)]
    (χs : MulChar (Residue R s) ℂ) (χA : MulChar (Residue R A) ℂ)
    (e : AddChar K ℂ) (he : IsTrivialOn R e)
    (ds : ResidueLifts R s) (vA : ResidueLifts R A) :
    finiteCoefficientWithLifts R s A h χs χA e ds vA =
      finiteCoefficient R s A h χs χA e := by
  unfold finiteCoefficient finiteCoefficientWithLifts
  apply Finset.sum_congr rfl
  intro d _
  split_ifs with hc
  · congr 1
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    apply double_phase_eq R s A h _ _ _ _ hs hA e he
    · rw [ds.property, (canonicalLifts R s).property]
    · rw [vA.property, (canonicalLifts R A).property]
    · simpa only [(canonicalLifts R s).property] using hc
  · rfl

private theorem residue_factor (R : Subring K) (s A x y : R)
    (h : residueMap R (s * A) x = residueMap R (s * A) y) :
    residueMap R s x = residueMap R s y := by
  obtain ⟨r, hr⟩ := residue_difference R (s * A) x y h
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  exact ⟨A * r, by rw [hr]; ring⟩

def residueDecomposition (R : Subring K) (s A : R)
    (ds : ResidueLifts R s) (vA : ResidueLifts R A) :
    Residue R A × Residue R s → Residue R (s * A) :=
  fun p => residueMap R (s * A) (vA.val p.1 + A * ds.val p.2)

private theorem residueDecomposition_bijective (R : Subring K) (s A : R)
    (hA : A ≠ 0) (ds : ResidueLifts R s) (vA : ResidueLifts R A) :
    Function.Bijective (residueDecomposition R s A ds vA) := by
  constructor
  · intro p q hpq
    obtain ⟨r, hr⟩ := residue_difference R (s * A) _ _ hpq
    have hv : p.1 = q.1 := by
      have hv' : residueMap R A (vA.val p.1) = residueMap R A (vA.val q.1) := by
        apply Ideal.Quotient.eq.mpr
        apply Ideal.mem_span_singleton.mpr
        refine ⟨s * r - ds.val p.2 + ds.val q.2, ?_⟩
        linear_combination hr
      simpa only [vA.property] using hv'
    apply Prod.ext hv
    have hl : vA.val p.1 = vA.val q.1 := congrArg vA.val hv
    have hj : ds.val p.2 - ds.val q.2 = s * r := by
      apply mul_left_cancel₀ hA
      rw [hl] at hr
      linear_combination hr
    have : residueMap R s (ds.val p.2) = residueMap R s (ds.val q.2) :=
      Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨r, hj⟩)
    simpa only [ds.property] using this
  · intro m
    let x := (canonicalLifts R (s * A)).val m
    let v := residueMap R A x
    obtain ⟨j, hj⟩ := residue_difference R A x (vA.val v) (by rw [vA.property])
    refine ⟨(v, residueMap R s j), ?_⟩
    change residueMap R (s * A) (vA.val v + A * ds.val (residueMap R s j)) = m
    rw [← (canonicalLifts R (s * A)).property m]
    obtain ⟨r, hr⟩ := residue_difference R s (ds.val (residueMap R s j)) j
      (ds.property _)
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    refine ⟨r, ?_⟩
    change vA.val v + A * ds.val (residueMap R s j) - x = s * A * r
    linear_combination A * hr - hj

def residueAddChar (R : Subring K) (s k : R) (hs : s ≠ 0)
    (e : AddChar K ℂ) (he : IsTrivialOn R e) (ds : ResidueLifts R s) :
    AddChar (Residue R s) ℂ where
  toFun j := e ((k : K) * (ds.val j : K) / (s : K))
  map_zero_eq_one' := by
    rw [linear_phase_eq R s hs e he (ds.val 0) 0 k (by simp [ds.property])]
    simp
  map_add_eq_mul' x y := by
    rw [linear_phase_eq R s hs e he (ds.val (x + y)) (ds.val x + ds.val y) k
      (by simp [ds.property])]
    rw [Subring.coe_add, mul_add, add_div, e.map_add_eq_mul]

private theorem residue_orthogonality (R : Subring K) (s k : R) (hs : s ≠ 0)
    [Fintype (Residue R s)] (e : AddChar K ℂ) (he : IsTrivialOn R e)
    (hp : IsPrimitiveAt R s e) (ds : ResidueLifts R s) :
    (∑ j : Residue R s, e ((k : K) * (ds.val j : K) / (s : K))) =
      if residueMap R s k = 0 then (exteriorNorm R s : ℂ) else 0 := by
  let ψ := residueAddChar R s k hs e he ds
  have hz : ψ = 0 ↔ residueMap R s k = 0 := by
    constructor
    · intro h
      by_contra hk
      obtain ⟨j, hj⟩ := hp k hk
      have heq := congrArg (fun f : AddChar (Residue R s) ℂ => f (residueMap R s j)) h
      change e ((k : K) * (ds.val (residueMap R s j) : K) / (s : K)) = 1 at heq
      rw [linear_phase_eq R s hs e he _ j k (ds.property _)] at heq
      exact hj heq
    · intro hk
      ext j
      change e ((k : K) * (ds.val j : K) / (s : K)) = 1
      rw [mul_comm]
      rw [linear_phase_eq R s hs e he k 0 (ds.val j) (by simpa using hk)]
      simp
  change (∑ j, ψ j) = _
  rw [AddChar.sum_eq_ite]
  simp only [hz, exteriorNorm, Nat.card_eq_fintype_card]

def rawRowTerm (R : Subring K) (s A h : R)
    [Fintype (Residue R s)] (χs : MulChar (Residue R s) ℂ)
    (χA : MulChar (Residue R A) ℂ) (e : AddChar K ℂ)
    (ds : ResidueLifts R s) (m : R) : ℂ :=
  gaussSumWithLifts R s χs e ds (-m) * χA (residueMap R A m) *
    e ((h : K) * (m : K) / ((s : K) * (A : K)))

private theorem rawRowTerm_eq (R : Subring K) (s A h x y : R)
    (hs : s ≠ 0) (hA : A ≠ 0) [Fintype (Residue R s)]
    (χs : MulChar (Residue R s) ℂ) (χA : MulChar (Residue R A) ℂ)
    (e : AddChar K ℂ) (he : IsTrivialOn R e) (ds : ResidueLifts R s)
    (hxy : residueMap R (s * A) x = residueMap R (s * A) y) :
    rawRowTerm R s A h χs χA e ds x = rawRowTerm R s A h χs χA e ds y := by
  obtain ⟨r, hr⟩ := residue_difference R (s * A) x y hxy
  have hxA : residueMap R A x = residueMap R A y :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨s * r, by rw [hr]; ring⟩)
  have hxs := residue_factor R s A x y hxy
  unfold rawRowTerm
  rw [hxA]
  have hg : gaussSumWithLifts R s χs e ds (-x) =
      gaussSumWithLifts R s χs e ds (-y) := by
    unfold gaussSumWithLifts
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    simp only [Subring.coe_neg]
    rw [mul_comm (-(x : K)), mul_comm (-(y : K))]
    exact linear_phase_eq R s hs e he (-x) (-y) (ds.val d)
      (by simpa only [map_neg] using congrArg Neg.neg hxs)
  rw [hg]
  congr 1
  change e ((h : K) * (x : K) / ((s * A : R) : K)) = _
  exact linear_phase_eq R (s * A) (mul_ne_zero hs hA) e he x y h hxy

private theorem phase_split (R : Subring K) (s A h d v j : R)
    (hs : s ≠ 0) (hA : A ≠ 0) (e : AddChar K ℂ) :
    e ((-(v + A * j : R) : K) * (d : K) / (s : K)) *
      e ((h : K) * ((v + A * j : R) : K) / ((s : K) * (A : K))) =
    e (((h : K) - (A : K) * (d : K)) * (v : K) / ((s : K) * (A : K))) *
      e (((h - A * d : R) : K) * (j : K) / (s : K)) := by
  rw [← e.map_add_eq_mul, ← e.map_add_eq_mul]
  congr 1
  have hs' : (s : K) ≠ 0 := by exact_mod_cast hs
  have hA' : (A : K) ≠ 0 := by exact_mod_cast hA
  push_cast
  field_simp
  <;> ring

private theorem rawRowTerm_decomposed (R : Subring K) (s A h : R)
    (hs : s ≠ 0) (hA : A ≠ 0) [Fintype (Residue R s)]
    (χs : MulChar (Residue R s) ℂ) (χA : MulChar (Residue R A) ℂ)
    (e : AddChar K ℂ) (ds : ResidueLifts R s) (vA : ResidueLifts R A)
    (v : Residue R A) (j : Residue R s) :
    rawRowTerm R s A h χs χA e ds (vA.val v + A * ds.val j) =
      ∑ d : Residue R s, χs d * χA v *
        e (((h : K) - (A : K) * (ds.val d : K)) * (vA.val v : K) /
          ((s : K) * (A : K))) *
        e (((h - A * ds.val d : R) : K) * (ds.val j : K) / (s : K)) := by
  have hA0 : residueMap R A A = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  unfold rawRowTerm gaussSumWithLifts
  simp only [map_add, map_mul, hA0, zero_mul, add_zero, vA.property]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Subring.coe_neg]
  apply Finset.sum_congr rfl
  intro d _
  have ht := phase_split R s A h (ds.val d) (vA.val v) (ds.val j) hs hA e
  calc
    _ = χs d * χA v *
        (e ((-(vA.val v + A * ds.val j : R) : K) * (ds.val d : K) / (s : K)) *
          e ((h : K) * ((vA.val v + A * ds.val j : R) : K) / ((s : K) * (A : K)))) := by ring
    _ = _ := by rw [ht]; ring

private theorem raw_transform (R : Subring K) (s A h : R)
    (hs : s ≠ 0) (hA : A ≠ 0)
    [Fintype (Residue R s)] [Fintype (Residue R A)]
    [Fintype (Residue R (s * A))]
    (χs : MulChar (Residue R s) ℂ) (χA : MulChar (Residue R A) ℂ)
    (e : AddChar K ℂ) (he : IsTrivialOn R e) (hp : IsPrimitiveAt R s e)
    (ds : ResidueLifts R s) (vA : ResidueLifts R A) :
    (∑ m : Residue R (s * A),
      rawRowTerm R s A h χs χA e ds ((canonicalLifts R (s * A)).val m)) =
    (exteriorNorm R s : ℂ) * finiteCoefficientWithLifts R s A h χs χA e ds vA := by
  rw [← Fintype.sum_bijective (residueDecomposition R s A ds vA)
    (residueDecomposition_bijective R s A hA ds vA)
    (fun p => rawRowTerm R s A h χs χA e ds (vA.val p.1 + A * ds.val p.2))
    (fun m => rawRowTerm R s A h χs χA e ds ((canonicalLifts R (s * A)).val m))
    (fun p => rawRowTerm_eq R s A h _ _ hs hA χs χA e he ds
      (by rw [(canonicalLifts R (s * A)).property]; rfl))]
  rw [Fintype.sum_prod_type]
  simp_rw [rawRowTerm_decomposed R s A h hs hA χs χA e ds vA]
  conv_lhs =>
    arg 2
    ext v
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, residue_orthogonality R s _ hs e he hp ds]
  unfold finiteCoefficientWithLifts
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hc : residueMap R s (h - A * ds.val d) = 0 ↔
      residueMap R s h = residueMap R s A * d := by
    rw [map_sub, map_mul, ds.property, sub_eq_zero]
  simp only [hc]
  split_ifs with hd
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  · simp

theorem exact_finite_transform (R : Subring K) (s A h : R)
    (hs : s ≠ 0) (hA : A ≠ 0)
    [Fintype (Residue R s)] [Fintype (Residue R A)]
    [Fintype (Residue R (s * A))]
    (χs : MulChar (Residue R s) ℂ) (χA : MulChar (Residue R A) ℂ)
    (e : AddChar K ℂ) (he : IsTrivialOn R e) (hprimitive : IsPrimitiveAt R s e) :
    rowTransform R s A h χs χA e =
      (Real.sqrt (exteriorNorm R s) : ℂ) * finiteCoefficient R s A h χs χA e := by
  have hn : (exteriorNorm R s : ℝ) > 0 := by
    exact_mod_cast (show 0 < exteriorNorm R s by
      simp only [exteriorNorm, Nat.card_eq_fintype_card]
      exact Fintype.card_pos)
  have hq : (Real.sqrt (exteriorNorm R s) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hn).ne'
  have hsq : (Real.sqrt (exteriorNorm R s) : ℂ) ^ 2 = (exteriorNorm R s : ℂ) := by
    exact_mod_cast Real.sq_sqrt hn.le
  unfold rowTransform rowTransformWithLifts
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  simp only [← mul_assoc]
  change (Real.sqrt (exteriorNorm R s) : ℂ)⁻¹ *
    (∑ m : Residue R (s * A), rawRowTerm R s A h χs χA e
      (canonicalLifts R s) ((canonicalLifts R (s * A)).val m)) = _
  rw [raw_transform R s A h hs hA χs χA e he hprimitive
    (canonicalLifts R s) (canonicalLifts R A)]
  change (Real.sqrt (exteriorNorm R s) : ℂ)⁻¹ *
    ((exteriorNorm R s : ℂ) * finiteCoefficient R s A h χs χA e) = _
  rw [← hsq]
  field_simp
  <;> ring

private theorem char_norm_le_one {T : Type*} [CommRing T] [Fintype T]
    (χ : MulChar T ℂ) (x : T) : ‖χ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have h := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)
    simpa only [MulChar.coe_equivToUnitHom] using h.le
  · rw [χ.map_nonunit hx, norm_zero]
    exact zero_le_one

theorem finiteCoefficient_norm_le (R : Subring K) (s A h : R)
    [Fintype (Residue R s)] [Fintype (Residue R A)]
    (χs : MulChar (Residue R s) ℂ) (χA : MulChar (Residue R A) ℂ)
    (e : AddChar K ℂ) (he : ∀ x : K, ‖e x‖ = 1) :
    ‖finiteCoefficient R s A h χs χA e‖ ≤
      (exteriorNorm R s : ℝ) * (exteriorNorm R A : ℝ) := by
  unfold finiteCoefficient finiteCoefficientWithLifts
  calc
    _ ≤ ∑ d : Residue R s, (exteriorNorm R A : ℝ) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro d _
      split_ifs
      · rw [norm_mul]
        calc
          _ ≤ 1 * (exteriorNorm R A : ℝ) := by
            apply mul_le_mul (char_norm_le_one χs d) _ (norm_nonneg _) zero_le_one
            calc
              _ ≤ ∑ v : Residue R A, (1 : ℝ) := by
                apply (norm_sum_le _ _).trans
                apply Finset.sum_le_sum
                intro v _
                rw [norm_mul, he, mul_one]
                exact char_norm_le_one χA v
              _ = (exteriorNorm R A : ℝ) := by simp [exteriorNorm, Nat.card_eq_fintype_card]
          _ = _ := one_mul _
      · simp
    _ = _ := by simp [exteriorNorm, Nat.card_eq_fintype_card]

private theorem finiteCoefficient_unit_invariant (R : Subring K) (s A h : R)
    (hs : s ≠ 0) (hA : A ≠ 0)
    [Fintype (Residue R s)] [Fintype (Residue R A)]
    (χs : MulChar (Residue R s) ℂ) (χA : MulChar (Residue R A) ℂ)
    (e : AddChar K ℂ) (he : IsTrivialOn R e) (c : Rˣ)
    (hcs : χs (residueMap R s (c : R)) = 1)
    (hcA : χA (residueMap R A ((c⁻¹ : Rˣ) : R)) = 1) :
    finiteCoefficient R s A ((c : R) * h) χs χA e =
      finiteCoefficient R s A h χs χA e := by
  let cs : (Residue R s)ˣ := Units.map (residueMap R s).toMonoidHom c
  let cA : (Residue R A)ˣ := Units.map (residueMap R A).toMonoidHom c⁻¹
  have hcs' : χs (cs : Residue R s) = 1 := hcs
  have hcA' : χA (cA : Residue R A) = 1 := hcA
  unfold finiteCoefficient finiteCoefficientWithLifts
  symm
  apply Fintype.sum_equiv cs.mulLeft
  intro d
  change (if residueMap R s h = residueMap R s A * d then _ else _) =
    (if residueMap R s ((c : R) * h) = residueMap R s A * ((cs : Residue R s) * d)
      then _ else _)
  have hcond : residueMap R s ((c : R) * h) =
      residueMap R s A * ((cs : Residue R s) * d) ↔
      residueMap R s h = residueMap R s A * d := by
    change (residueMap R s (c : R)) * residueMap R s h =
      residueMap R s A * ((cs : Residue R s) * d) ↔ _
    change (cs : Residue R s) * residueMap R s h =
      residueMap R s A * ((cs : Residue R s) * d) ↔ _
    rw [mul_left_comm]
    simpa only [Units.mulLeft_apply] using
      cs.mulLeft.injective.eq_iff (a := residueMap R s h) (b := residueMap R s A * d)
  by_cases hd : residueMap R s h = residueMap R s A * d
  · rw [if_pos hd, if_pos (hcond.mpr hd)]
    simp only [Units.mulLeft_apply]
    rw [map_mul, hcs', one_mul]
    congr 1
    apply Fintype.sum_equiv cA.mulLeft
    intro v
    change χA v * e _ = χA ((cA : Residue R A) * v) * e _
    rw [map_mul, hcA', one_mul]
    congr 1
    symm
    calc
      _ = e (((((c : R) * h : R) : K) - (A : K) *
          (((c : R) * (canonicalLifts R s).val d : R) : K)) *
          ((((c⁻¹ : Rˣ) : R) * (canonicalLifts R A).val v : R) : K) /
          ((s : K) * (A : K))) := by
        apply double_phase_eq R s A ((c : R) * h) _ _ _ _ hs hA e he
        · rw [(canonicalLifts R s).property, map_mul, (canonicalLifts R s).property]
          rfl
        · rw [(canonicalLifts R A).property, map_mul, (canonicalLifts R A).property]
          rfl
        · simpa only [map_mul, (canonicalLifts R s).property, mul_left_comm] using
            congrArg (fun x => residueMap R s (c : R) * x) hd
      _ = _ := by
        congr 1
        push_cast
        have hu : (c : R).val * (((c⁻¹ : Rˣ) : R) : K) = 1 := by
          exact_mod_cast c.mul_inv
        congr 1
        calc
          _ = ((c : R) : K) * (((c⁻¹ : Rˣ) : R) : K) *
              (((h : K) - (A : K) * ((canonicalLifts R s).val d : K)) *
                ((canonicalLifts R A).val v : K)) := by ring
          _ = _ := by rw [hu, one_mul]
  · rw [if_neg hd, if_neg (fun hn => hd (hcond.mp hn))]

private theorem sixth_unit_character {T : Type*} [CommRing T]
    (χ : MulChar T ℂ) (hχ : χ ^ 6 = 1) (u : Tˣ) : χ ((u ^ 6 : Tˣ) : T) = 1 := by
  rw [Units.val_pow_eq_pow_val, map_pow, ← χ.pow_apply_coe 6 u, hχ,
    MulChar.one_apply_coe]

theorem finiteCoefficient_sixth_unit_invariant (R : Subring K) (s A h : R)
    (hs : s ≠ 0) (hA : A ≠ 0)
    [Fintype (Residue R s)] [Fintype (Residue R A)]
    (χs : MulChar (Residue R s) ℂ) (χA : MulChar (Residue R A) ℂ)
    (hχs : χs ^ 6 = 1) (hχA : χA ^ 6 = 1)
    (e : AddChar K ℂ) (he : IsTrivialOn R e) (u : Rˣ) :
    finiteCoefficient R s A (((u ^ 6 : Rˣ) : R) * h) χs χA e =
      finiteCoefficient R s A h χs χA e := by
  apply finiteCoefficient_unit_invariant R s A h hs hA χs χA e he (u ^ 6)
  · have H := sixth_unit_character χs hχs (Units.map (residueMap R s).toMonoidHom u)
    rw [Units.val_pow_eq_pow_val, map_pow] at H ⊢
    rw [map_pow]
    exact H
  · have H := sixth_unit_character χA hχA (Units.map (residueMap R A).toMonoidHom u⁻¹)
    rw [← inv_pow, Units.val_pow_eq_pow_val, map_pow]
    rw [Units.val_pow_eq_pow_val, map_pow] at H
    rw [map_pow]
    exact H

end

end DedekindZetaZeroFree.FiniteTransform

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.PrimitiveResidueCharacters
section






namespace DedekindZetaZeroFree

open scoped Classical

def IsPrimitiveResidueCharacter {A : Type*} [CommRing A]
    (χ : MulChar A ℂ) : Prop :=
  ∀ n : A, ¬ IsUnit n →
    ∃ a : Aˣ, χ (a : A) ≠ 1 ∧ n * ((a : A) - 1) = 0

def IsOrthogonalResidueAddChar {A : Type*} [CommRing A] [Fintype A]
    (ψ : AddChar A ℂ) : Prop :=
  ∀ n : A, n ≠ 0 → ∑ d : A, ψ (n * d) = 0

private lemma residue_shifted {A : Type*} [CommRing A] [Fintype A]
    (χ : MulChar A ℂ) (ψ : AddChar A ℂ)
    (hp : IsPrimitiveResidueCharacter χ) (n : A) :
    gaussSum χ⁻¹ (ψ.mulShift n) = χ n * gaussSum χ⁻¹ ψ := by
  by_cases hn : IsUnit n
  · simpa using gaussSum_mulShift_eq χ⁻¹ ψ hn.unit
  · obtain ⟨a, ha, hna⟩ := hp n hn
    have hna' : n * (a : A) = n := by linear_combination hna
    have hs : (ψ.mulShift n).mulShift (a : A) = ψ.mulShift n := by
      rw [AddChar.mulShift_mulShift, hna']
    have he := gaussSum_mulShift χ⁻¹ (ψ.mulShift n) a
    rw [hs] at he
    have hi : χ⁻¹ (a : A) ≠ 1 := by
      simpa [MulChar.inv_apply_eq_inv'] using ha
    rw [MulChar.map_nonunit χ hn, zero_mul]
    exact eq_zero_of_mul_eq_self_left hi he

private lemma residue_inversion {A : Type*} [CommRing A] [Fintype A]
    (χ : MulChar A ℂ) (ψ : AddChar A ℂ)
    (ho : IsOrthogonalResidueAddChar ψ) :
    (∑ n : A, gaussSum χ⁻¹ (ψ.mulShift n) * ψ (-n)) = (Fintype.card A : ℂ) := by
  simp only [gaussSum, AddChar.mulShift_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← AddChar.map_add_eq_mul]
  simp only [← sub_eq_add_neg, ← mul_sub_one]
  have hor (d : A) : (∑ n : A, ψ (n * (d - 1))) =
      if d = 1 then (Fintype.card A : ℂ) else 0 := by
    split_ifs with hd
    · simp [hd]
    · simpa [mul_comm] using ho (d - 1) (sub_ne_zero.mpr hd)
  simp_rw [← Finset.mul_sum, hor]
  simp

private lemma residue_unit_sum {A : Type*} [CommRing A] [Fintype A]
    (χ : MulChar A ℂ) (ψ : AddChar A ℂ) (n : A) :
    (∑ d : Aˣ, χ⁻¹ (d : A) * ψ (n * (d : A))) =
      gaussSum χ⁻¹ (ψ.mulShift n) := by
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro d hd
    have hnu : ¬ IsUnit d := by
      rintro ⟨u, rfl⟩
      exact hd ⟨u, rfl⟩
    simp [MulChar.map_nonunit _ hnu]
  · intro d
    rfl

theorem detector_gauss_residue
    (A : Type*) [CommRing A] [Fintype A]
    (χ : MulChar A ℂ) (ψ : AddChar A ℂ)
    (hprimitive : IsPrimitiveResidueCharacter χ)
    (horthogonal : IsOrthogonalResidueAddChar ψ) :
    ‖gaussSum χ⁻¹ ψ‖ ^ 2 = (Fintype.card A : ℝ) ∧
      (∀ n : A, χ n = (gaussSum χ⁻¹ ψ)⁻¹ *
        ∑ d : Aˣ, χ⁻¹ (d : A) * ψ (n * (d : A))) ∧
      (∀ n : A, ¬ IsUnit n →
        (gaussSum χ⁻¹ ψ)⁻¹ *
          (∑ d : Aˣ, χ⁻¹ (d : A) * ψ (n * (d : A))) = 0) := by
  have hprod : gaussSum χ⁻¹ ψ * star (gaussSum χ⁻¹ ψ) = (Fintype.card A : ℂ) := by
    have hi := residue_inversion χ ψ horthogonal
    simp_rw [residue_shifted χ ψ hprimitive] at hi
    simp only [mul_comm (χ _) (gaussSum χ⁻¹ ψ), mul_assoc] at hi
    rw [← Finset.mul_sum] at hi
    rw [star_gaussSum_eq, inv_inv]
    simpa only [gaussSum, AddChar.inv_apply] using hi
  have hnorm : ‖gaussSum χ⁻¹ ψ‖ ^ 2 = (Fintype.card A : ℝ) := by
    have hr := congrArg Complex.re hprod
    simpa only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.natCast_re] using hr
  have hnz : gaussSum χ⁻¹ ψ ≠ 0 := by
    intro hz
    have hc : (Fintype.card A : ℝ) > 0 := by exact_mod_cast Fintype.card_pos
    rw [hz, norm_zero, zero_pow (by decide)] at hnorm
    linarith
  refine ⟨hnorm, ?_, ?_⟩
  · intro n
    rw [residue_unit_sum, residue_shifted χ ψ hprimitive, mul_left_comm, inv_mul_cancel₀ hnz, mul_one]
  · intro n hn
    rw [residue_unit_sum, residue_shifted χ ψ hprimitive, MulChar.map_nonunit χ hn, zero_mul, mul_zero]

end DedekindZetaZeroFree

end
