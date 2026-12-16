-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0279
public import DZ436.P0295
public import DZ436.P0288
public import DZ436.P0282
public import DZ436.P0272
public import DZ436.P0296
public import DZ436.P0292

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Cubic.DoubleKernelFactorization
section







namespace DedekindZetaZeroFree.KPActualFullKernelArithmetic

open scoped NumberField Valued
open NumberField IsDedekindDomain
open KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneOpenCellKernel KPRankOneLiftedRegulatedDiagonalAlgebra
open KPActualScalarBinding
open KPRankOneCenterInducedDiagonalComparison

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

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
private lemma norm_mul (x y : (LocalField F q)ˣ) (z : ℂ) :
    normPower (LocalField F q) (x * y) z =
      normPower (LocalField F q) x z * normPower (LocalField F q) y z := by
  rw [normPower, localAbs_mul, Real.log_mul (ne_of_gt (localAbs_pos _ x))
    (ne_of_gt (localAbs_pos _ y)), Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl
private lemma norm_pow (x : (LocalField F q)ˣ) (n : ℕ) (z : ℂ) :
    normPower (LocalField F q) (x ^ n) z = normPower (LocalField F q) x (n * z) := by
  have ha : localAbs (LocalField F q) (x ^ n) = localAbs (LocalField F q) x ^ n := by
    induction n with
    | zero => simp [localAbs_one]
    | succ n ih => rw [pow_succ, localAbs_mul, ih, pow_succ]
  simp only [normPower, ha, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring
private lemma Bpow (x y : (LocalField F q)ˣ) (i j : ℤ) :
    KPHilbert.B3 F ζ hζ (Sum.inr q) (x^i) (y^j) =
      KPHilbert.B3 F ζ hζ (Sum.inr q) x y ^ (i*j) := by
  let BL (c : (LocalField F q)ˣ) : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := fun x => KPHilbert.B3 F ζ hζ (Sum.inr q) x c
      map_one' := BoneL F ζ hζ q c
      map_mul' := fun x y => (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1 x y c }
  let BR (c : (LocalField F q)ˣ) : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := KPHilbert.B3 F ζ hζ (Sum.inr q) c
      map_one' := BoneR F ζ hζ q c
      map_mul' := (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1 c }
  change BL (y^j) (x^i) = _
  rw [map_zpow]
  change (BR x (y^j)) ^ i = _
  rw [map_zpow, ← zpow_mul, Int.mul_comm]; rfl

private lemma ratio_phase (c x y : (LocalField F q)ˣ) :
    KPHilbert.B3 F ζ hζ (Sum.inr q) ((c*x)^2)⁻¹ ((x*y^3)^2) ^ 2 =
      KPHilbert.B3 F ζ hζ (Sum.inr q) c x := by
  have hL := (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1
  have hR := (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1
  have hcube := (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.1
  have hm : ((c*x)^2)⁻¹ = c^(-2:ℤ)*x^(-2:ℤ) := by simp [mul_pow, mul_inv_rev, zpow_neg]; ac_rfl
  have hn : (x*y^3)^2 = x^2*(y^2)^3 := by simp [mul_pow, ← pow_mul]
  rw [hm, hn, hR, (hcube _ _).2, mul_one, hL]
  have hs : KPHilbert.B3 F ζ hζ (Sum.inr q) (x^(-2:ℤ)) (x^2) = 1 := by
    have he := Bpow F ζ hζ q x x (-2) 2
    simp only [Int.reduceNeg, zpow_ofNat] at he
    rw [he, (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.2 x |>.1]; simp
  rw [hs, mul_one]
  have hp := Bpow F ζ hζ q c x (-2) 2
  simp only [Int.reduceNeg, zpow_ofNat] at hp
  rw [hp]
  let w := KPHilbert.B3 F ζ hζ (Sum.inr q) c x
  have hw : w^3=1 := Subtype.ext w.property
  change (w^(-4:ℤ))^2=w
  have he : (-4:ℤ) = 2-2*3 := by omega
  rw [he, zpow_sub, zpow_mul]
  simp only [zpow_ofNat]
  rw [← pow_mul, show 2*3=3*2 by omega, pow_mul, hw]
  simp only [one_pow, inv_one, mul_one]
  rw [← pow_mul]
  norm_num only [Nat.reduceMul]
  rw [show 4=3+1 by omega, pow_add, hw]; simp

private lemma actual_word
    (S : ActualKPBinding F ζ hζ q) (P : Polarization S.heisenberg)
    (c x y : (LocalField F q)ˣ) :
    S.borel.weyl ((S.openCell P).rootTorus (c*x)) *
      (S.openCell P).rootTorus (x*y^3) =
    (S.central (KPHilbert.B3 F ζ hζ (Sum.inr q) c x) : _) *
      (S.borel.weyl ((S.openCell P).rootTorus c) *
        (S.openCell P).rootTorus 1) *
      (S.borel.cubeLift (y^2) : _) := by
  have hr (w : (LocalField F q)ˣ) :
      ((S.openCell P).rootTorus w : Cover F ζ hζ q) =
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (w^2) := by
    rw [← S.torus_full, (S.openCell P).torus_eq]; rfl
  have hw (w : (LocalField F q)ˣ) :
      (S.borel.weyl ((S.openCell P).rootTorus w) : Cover F ζ hζ q) =
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (w^2)⁻¹ := by
    rw [← S.torus_full, S.borel.weyl_from_lift, S.torus_full, hr,
      (S.openCell P).weyl_eq]
    have he : signedWeyl F ζ hζ q = KPPGLLocalCover.signedW F ζ hζ (Sum.inr q) := by
      unfold signedWeyl; rw [signedWeyl_eq_prescribed_signed]; rfl
    rw [he, WeylAux.signedW_conjugates_A]
  apply Subtype.val_injective
  simp only [Subgroup.coe_mul, hw, hr, S.central_actual, S.cube_actual]
  rw [KPPGLLocalCover.A_mul, ratio_phase]
  simp only [one_pow]
  have hB1 : KPHilbert.B3 F ζ hζ (Sum.inr q) (c^2)⁻¹ 1 = 1 := BoneR F ζ hζ q _
  rw [KPPGLLocalCover.A_mul, hB1]
  simp only [one_pow, map_one, one_mul, mul_one]
  rw [mul_assoc, KPPGLLocalCover.A_mul,
    (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.1 _ _ |>.2]
  simp only [one_pow, map_one, one_mul]
  congr 2
  simp only [mul_pow, inv_pow]
  group
  rw [mul_right_comm (x^(-2:ℤ)), ← zpow_add, neg_add_cancel]
  simp

private lemma center_word_action
    (S : ActualKPBinding F ζ hζ q) (P : Polarization S.heisenberg)
    (c x y : (LocalField F q)ˣ)
    (V : CenterModule S.heisenberg) (h : KPExceptionalRaw.actualTorus F ζ hζ q) :
    ((centerTorus F ζ hζ q S.heisenberg S.borel .minus ((S.openCell P).rootTorus (c*x)))
      ((centerTorus F ζ hζ q S.heisenberg S.borel .plus
        ((S.openCell P).rootTorus (x*y^3))) V)).val h =
      (KPExceptionalRaw.ordinaryIota F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q) c x) : ℂ) *
      normPower (LocalField F q) ((y^2)^3) (1/6) *
      ((centerTorus F ζ hζ q S.heisenberg S.borel .minus ((S.openCell P).rootTorus c))
        ((centerTorus F ζ hζ q S.heisenberg S.borel .plus
          ((S.openCell P).rootTorus 1)) V)).val h := by
  change V.val (h * S.borel.weyl ((S.openCell P).rootTorus (c*x)) *
    (S.openCell P).rootTorus (x*y^3)) = _
  rw [mul_assoc, actual_word F ζ hζ q S P]
  let e := KPHilbert.B3 F ζ hζ (Sum.inr q) c x
  let W := S.borel.weyl ((S.openCell P).rootTorus c) * (S.openCell P).rootTorus 1
  let C := S.borel.cubeLift (y^2)
  have hcent (z : S.heisenberg.C) (g : KPExceptionalRaw.actualTorus F ζ hζ q) :
      g * z = z * g := (Subgroup.mem_center_iff.mp (S.heisenberg.central z.property) g)
  change V.val (h * (((S.central e : _) * W) * (C : _))) = _
  rw [← mul_assoc, ← mul_assoc, hcent (S.central e), mul_assoc, mul_assoc,
    V.property]
  rw [← mul_assoc, hcent C, V.property]
  change (S.heisenberg.ω (S.central e) : ℂ) *
    ((S.heisenberg.ω (S.borel.cubeLift (y^2)) : ℂ) * V.val (h*W)) = _
  rw [S.central_character, S.borel.exceptional_cube]
  change _ = _ * _ * V.val (h * S.borel.weyl ((S.openCell P).rootTorus c) *
    (S.openCell P).rootTorus 1)
  simp [W, C, e, mul_assoc]

private lemma norm_unram_direct (s : ℂ) (r t : ℂˣ)
    (hr : (r : ℂ) = KPRankOneRootParameter.r (LocalField F q) s)
    (ht : (t : ℂ) = (residueCardinality (LocalField F q) : ℂ)⁻¹ * (r : ℂ)^6)
    (y : (LocalField F q)ˣ) :
    normPower (LocalField F q) y (1+6*s) = KPCubicExpansion.omega (LocalField F q) t y := by
  let L : ℂ := Real.log (residueCardinality (LocalField F q) : ℝ)
  have hq : 0 < (residueCardinality (LocalField F q) : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField (ValuativeRel.valuation (LocalField F q)).integer))
  have hl : (Real.log (localAbs (LocalField F q) y) : ℂ) =
      -(KPCubicExpansion.valuationExponent (LocalField F q) y : ℂ) * L := by
    simp only [localAbs, KPCubicExpansion.valuationExponent]
    rw [Real.log_rpow hq]
    rw [Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_neg, neg_neg]
  have he : Complex.exp (-(1+6*s)*L) = (t:ℂ) := by
    rw [show -(1+6*s)*L = -L+6*(-s*L) by ring, Complex.exp_add]
    rw [show (6:ℂ)=((6:ℕ):ℂ) by norm_num, Complex.exp_nat_mul]
    change Complex.exp (-L) * KPRankOneRootParameter.r (LocalField F q) s ^ 6 = _
    rw [← hr, ht]; congr 1
    rw [Complex.exp_neg]; congr 1
    exact (Complex.ofReal_exp (Real.log (residueCardinality (LocalField F q) : ℝ))).symm |>.trans
      (congrArg Complex.ofReal (Real.exp_log hq))
  rw [normPower, hl]
  rw [show (1+6*s)*(-(KPCubicExpansion.valuationExponent (LocalField F q) y : ℂ)*L) =
    (KPCubicExpansion.valuationExponent (LocalField F q) y : ℂ)*(-(1+6*s)*L) by ring,
    Complex.exp_int_mul, he]
  simp [KPCubicExpansion.omega]

private lemma norm_weights (c x y : (LocalField F q)ˣ) (s ρ : ℂ) :
    normPower (LocalField F q) ((c*x)^2) (-s) *
      normPower (LocalField F q) ((x*y^3)^2) s *
      normPower (LocalField F q) ((y^2)^3) (1/6) *
      normPower (LocalField F q) (c*x) ρ =
    normPower (LocalField F q) y (1+6*s) * normPower (LocalField F q) c ρ *
      normPower (LocalField F q) (c^2) (-s) * normPower (LocalField F q) x ρ := by
  simp only [norm_pow, norm_mul]
  simp only [normPower]
  repeat rw [← Complex.exp_add]
  congr 1
  ring

theorem actual_doubleKernel_all_ratios
    (S : ActualKPBinding F ζ hζ q) (P : Polarization S.heisenberg)
    [DecidableEq S.D]
    (rep : S.D → KPExceptionalRaw.actualTorus F ζ hζ q)
    (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (φ : LocalField F q → ℂ) (s ρ : ℂ) (r t : ℂˣ)
    (hr : (r : ℂ) = KPRankOneRootParameter.r (LocalField F q) s)
    (ht : (t : ℂ) = (residueCardinality (LocalField F q) : ℂ)⁻¹ * (r : ℂ) ^ 6)
    (h : KPExceptionalRaw.actualTorus F ζ hζ q)
    (a b u v : (LocalField F q)ˣ) :
    doubleKernel F ζ hζ q S.heisenberg S.borel P (S.openCell P)
        rep hrep d φ s ρ h a b u v =
      KPCubicExpansion.omega (LocalField F q) t (u / v) *
        normPower (LocalField F q) (b / a) ρ *
        (KPExceptionalRaw.ordinaryIota F ζ hζ
          (KPHilbert.B3 F ζ hζ (Sum.inr q) (b / a) (a * v ^ 3)) : ℂ) *
        doubleKernel F ζ hζ q S.heisenberg S.borel P (S.openCell P)
          rep hrep d (fun _ => 1) s 0 h 1 (b / a) 1 1 *
        φ (((a * v ^ 3 : (LocalField F q)ˣ) : LocalField F q) *
          (((u / v : (LocalField F q)ˣ) : LocalField F q) ^ 3 +
            ((b / a : (LocalField F q)ˣ) : LocalField F q))) *
        normPower (LocalField F q) (a * v ^ 3) ρ := by
  let c := b/a
  let x := a*v^3
  let y := u/v
  have hc : c*x = b*v^3 := by dsimp [c,x]; simp [← mul_assoc]
  have hx : x*y^3 = a*u^3 := by dsimp [x,y]; simp [div_eq_mul_inv, mul_pow, inv_pow, mul_comm, mul_left_comm, mul_assoc]
  have hφ : sourceTranslation F q a b u v =
      (x:LocalField F q)*((y:LocalField F q)^3+(c:LocalField F q)) := by
    dsimp [sourceTranslation,c,x,y]
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
    field_simp
  dsimp only [doubleKernel, reverseIncrement]
  simp only [kappa_eq_one F ζ hζ q, S.openCell_ordinary, map_one, Units.val_one,
    one_mul, one_pow, mul_one]
  have n1 : ∀ z : ℂ, normPower (LocalField F q) 1 z = 1 := by
    intro z; simp [normPower, localAbs_one]
  have n0 : ∀ w : (LocalField F q)ˣ, normPower (LocalField F q) w 0 = 1 := by
    intro w; simp [normPower]
  simp only [n1, n0, mul_one]
  rw [hφ, ← hc, ← hx]
  simp only [map_smul]
  have hsval (z : ℂ) (V : CenterModule S.heisenberg) :
      (z • V).val h = z * V.val h := rfl
  simp only [hsval, one_smul]
  rw [center_word_action F ζ hζ q S P c x y]
  change _ = KPCubicExpansion.omega (LocalField F q) t y * normPower (LocalField F q) c ρ *
    (KPExceptionalRaw.ordinaryIota F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q) c x) : ℂ) *
    (normPower (LocalField F q) (c^2) (-s) * _) * φ ((x:LocalField F q)*((y:LocalField F q)^3+(c:LocalField F q))) *
    normPower (LocalField F q) x ρ
  rw [← norm_unram_direct F q s r t hr ht]
  have he := norm_weights F q c x y s ρ
  linear_combination (KPExceptionalRaw.ordinaryIota F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q) c x) : ℂ) *
    φ ((x:LocalField F q)*((y:LocalField F q)^3+(c:LocalField F q))) *
    (((centerTorus F ζ hζ q S.heisenberg S.borel .minus ((S.openCell P).rootTorus c))
      ((centerTorus F ζ hζ q S.heisenberg S.borel .plus ((S.openCell P).rootTorus 1))
        ((centerCoordinates S.heisenberg rep hrep).symm (Pi.single d 1)))).val h) * he

end
end DedekindZetaZeroFree.KPActualFullKernelArithmetic

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RationalMatrixEntries
section






open scoped NumberField Valued
open NumberField IsDedekindDomain ValuativeRel
noncomputable section
namespace DedekindZetaZeroFree.KPActualResidueSources.UcProposal
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPRankOneOpenCellKernel
open KPRankOneLiftedRegulatedDiagonalAlgebra KPRankOneCenterInducedDiagonalComparison
open KPActualScalarBinding
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable (S : ActualKPBinding F ζ hζ q) (P : Polarization S.heisenberg)
variable [DecidableEq S.D]

def actualUc (rep : S.D → KPExceptionalRaw.actualTorus F ζ hζ q)
    (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (c : (LocalField F q)ˣ) (s : ℂ) (h : KPExceptionalRaw.actualTorus F ζ hζ q) : ℂ :=
  doubleKernel F ζ hζ q S.heisenberg S.borel P (S.openCell P)
    rep hrep d (fun _ => 1) s 0 h 1 c 1 1

end DedekindZetaZeroFree.KPActualResidueSources.UcProposal

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ReverseShellExpansion
section








section

namespace DedekindZetaZeroFree.KPActualResidueSources
open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison
open KPRankOneReverseRegulatorShellsRaw KPActualScalarBinding
open KPRankOneReverseLaurentShellExpansion KPActualResidueSources
noncomputable section
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable (S : ActualKPBinding F ζ hζ q) (P : Polarization S.heisenberg) [DecidableEq S.D]
variable (I : IwasawaData S.borel) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
variable (J : CenterStandardFamily F ζ hζ q S.heisenberg S.borel I μ)
variable (rep : S.D → KPExceptionalRaw.actualTorus F ζ hζ q)
variable (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
variable (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)

theorem actual_small_tail_specialization :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      MeasurableSet (smallRegion F q N) ∧
      ∃ p : KPExceptionalRaw.actualTorus F ζ hζ q → ShellNumerator,
        ∀ r : ℂˣ, IsRegular F q r → ∀ lam : ℂ, ConvergenceRegion F q r lam →
          ∀ h : KPExceptionalRaw.actualTorus F ζ hζ q,
          IntegrableOn
            (reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
              rep hrep d φ hφ hcφ r lam h)
            (smallRegion F q N) (multiplicativeMeasure F q μ) ∧
          (∫ v in smallRegion F q N,
            reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
              rep hrep d φ hφ hcφ r lam h v ∂multiplicativeMeasure F q μ) =
            evaluateNumerator (p h) r (Q F q lam) /
              ((1 - t F q r) * smallFactor F q r (Q F q lam)) := by
  exact small_tail_shells F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
    rep hrep d φ hφ hcφ

theorem actual_finite_annulus_specialization (N : ℕ) :
    MeasurableSet (annulusRegion F q N) ∧
      ∃ p : KPExceptionalRaw.actualTorus F ζ hζ q → ShellNumerator,
        ∀ r : ℂˣ, IsRegular F q r → ∀ lam : ℂ,
          ∀ h : KPExceptionalRaw.actualTorus F ζ hζ q,
          IntegrableOn
            (reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
              rep hrep d φ hφ hcφ r lam h)
            (annulusRegion F q N) (multiplicativeMeasure F q μ) ∧
          (∫ v in annulusRegion F q N,
            reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
              rep hrep d φ hφ hcφ r lam h v ∂multiplicativeMeasure F q μ) =
            evaluateNumerator (p h) r (Q F q lam) / (1 - t F q r) := by
  obtain ⟨L, χ, _, hL, hforward, _⟩ := actual_forward_uniform_infinity_data
    F ζ hζ q S P I μ J rep hrep d φ hφ hcφ
  obtain ⟨E, c, hc, hexp⟩ := FiniteAnnulusSteps.reverse_compact_laurent_annulus
    F ζ hζ q S.heisenberg S.borel P I μ (S.openCell P) L hL χ N
  have hmeas : MeasurableSet (annulusRegion F q N) := by
    letI : BorelSpace (LocalField F q)ˣ := ⟨by
      change MeasurableSpace.comap Units.val inferInstance = _
      rw [@BorelSpace.measurable_eq (LocalField F q) _ _ _,
        Units.isEmbedding_val₀.isInducing.eq_induced]
      exact borel_comap.symm⟩
    exact (FiniteAnnulusSteps.reverse_compact_valuationIndex_locallyConstant F q).continuous.measurable measurableSet_Icc
  refine ⟨hmeas, fun h => integratedShellNumerator
    ((multiplicativeMeasure F q μ).restrict (annulusRegion F q N)) E (c h), ?_⟩
  intro r hr lam h
  apply setIntegral_finite_shell_expansion (multiplicativeMeasure F q μ)
    (annulusRegion F q N) hmeas E (c h) (hc h) (r : ℂ) (Q F q lam)
    (1 - t F q (r : ℂ))
    (reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
      rep hrep d φ hφ hcφ r lam h)
  intro v hv
  simpa only [FiniteAnnulusSteps.reverseCompactLaurentIntegrand, reverseIntegrand,
    hforward r hr] using hexp r hr lam h v hv

end
end DedekindZetaZeroFree.KPActualResidueSources

end

section

namespace DedekindZetaZeroFree.KPActualResidueSources
open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison
open KPRankOneReverseRegulatorShellsRaw KPActualScalarBinding
open KPRankOneReverseLaurentShellExpansion
noncomputable section
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable (S : ActualKPBinding F ζ hζ q) (P : Polarization S.heisenberg) [DecidableEq S.D]
variable (I : IwasawaData S.borel) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
variable (J : CenterStandardFamily F ζ hζ q S.heisenberg S.borel I μ)
variable (rep : S.D → KPExceptionalRaw.actualTorus F ζ hζ q)
variable (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
variable (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)

private theorem infinity_factor_ne_zero (lam : ℂ) (hlam : lam.re < 1) :
    infinityFactor F q (Q F q lam) ≠ 0 := by
  have hq : 0 < (residueCardinality (LocalField F q) : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField
      (Valuation.integer (valuation (LocalField F q)))))
  have hnormQ : ‖Q F q lam‖ = (residueCardinality (LocalField F q) : ℝ).rpow (-lam.re) := by
    simp only [Q, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero, Real.rpow_eq_pow,
      Real.rpow_def_of_pos hq]
    congr 1
    ring
  have hn : ‖(residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ) *
      Q F q lam ^ (-3 : ℤ)‖ =
      (residueCardinality (LocalField F q) : ℝ).rpow (3 * lam.re - 3) := by
    rw [norm_mul, norm_zpow, norm_zpow, hnormQ]
    have hnat : ‖(residueCardinality (LocalField F q) : ℂ)‖ =
        (residueCardinality (LocalField F q) : ℝ) := by simp
    rw [hnat, Real.rpow_eq_pow, ← Real.rpow_intCast, ← Real.rpow_intCast,
      ← Real.rpow_mul hq.le, ← Real.rpow_add hq, Real.rpow_eq_pow]
    congr 1
    norm_num
    ring
  have hlt : ‖(residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ) *
      Q F q lam ^ (-3 : ℤ)‖ < 1 := by
    rw [hn, Real.rpow_eq_pow]
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · exact_mod_cast (Finite.one_lt_card : 1 < residueCardinality (LocalField F q))
    · linarith
  intro he
  have heq : (residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ) *
      Q F q lam ^ (-3 : ℤ) = 1 := (sub_eq_zero.mp he).symm
  rw [heq, norm_one] at hlt
  exact lt_irrefl _ hlt

private theorem infinity_region_measurable (N : ℕ) :
    MeasurableSet (infinityRegion F q N) := by
  letI : BorelSpace (LocalField F q)ˣ := ⟨by
    change MeasurableSpace.comap Units.val inferInstance = _
    rw [@BorelSpace.measurable_eq (LocalField F q) _ _ _,
      Units.isEmbedding_val₀.isInducing.eq_induced]
    exact borel_comap.symm⟩
  exact (FiniteAnnulusSteps.reverse_compact_valuationIndex_locallyConstant F q).continuous.measurable measurableSet_Ioi

private theorem regions_union (N : ℕ) :
    (smallRegion F q N ∪ annulusRegion F q N) ∪ infinityRegion F q N = Set.univ := by
  ext v
  simp only [Set.mem_union, smallRegion, annulusRegion, infinityRegion,
    Set.mem_setOf_eq, Set.mem_univ, iff_true]
  omega

private theorem regions_disjoint (N : ℕ) :
    Disjoint (smallRegion F q N) (annulusRegion F q N) ∧
    Disjoint (smallRegion F q N ∪ annulusRegion F q N) (infinityRegion F q N) := by
  constructor <;> rw [Set.disjoint_left] <;> intro v hv hw
  · simp only [smallRegion, annulusRegion, Set.mem_setOf_eq] at hv hw
    omega
  · simp only [Set.mem_union, smallRegion, annulusRegion, infinityRegion,
      Set.mem_setOf_eq] at hv hw
    omega

theorem actual_reverse_shell_expansion :
    ∃ p : KPExceptionalRaw.actualTorus F ζ hζ q → ShellNumerator,
      ∀ r : ℂˣ, IsRegular F q r → ∀ lam : ℂ,
        ConvergenceRegion F q r lam → ∀ h : KPExceptionalRaw.actualTorus F ζ hζ q,
        Integrable (reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J
          (S.openCell P) rep hrep d φ hφ hcφ r lam h) (multiplicativeMeasure F q μ) ∧
        H F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
          rep hrep d φ hφ hcφ r lam h =
          evaluateNumerator (p h) r (Q F q lam) /
            shellDenominator F q r (Q F q lam) := by
  classical
  obtain ⟨N₀, hs⟩ := actual_small_tail_specialization F ζ hζ q S P I μ J
    rep hrep d φ hφ hcφ
  obtain ⟨NInf, hi⟩ := actual_infinity_tail_specialization F ζ hζ q S P I μ J
    rep hrep d φ hφ hcφ
  let N := max N₀ NInf
  obtain ⟨hms, p₀, hp₀⟩ := hs N (le_max_left _ _)
  obtain ⟨hmA, pA, hpA⟩ := actual_finite_annulus_specialization F ζ hζ q S P I μ J
    rep hrep d φ hφ hcφ N
  obtain ⟨pInf, hpInf⟩ := hi N (le_max_right _ _)
  choose p hp using fun h : KPExceptionalRaw.actualTorus F ζ hζ q =>
    combine_laurent_shell_numerators F q (p₀ h) (pA h) (pInf h)
  refine ⟨p, ?_⟩
  intro r hr lam hlam h
  have hsmall := KPRankOneReverseLaurentShellExpansion.smallTail_factor_ne_zero F q r lam hlam
  have hlarge := infinity_factor_ne_zero F q lam hlam.1
  have hden : shellDenominator F q (r : ℂ) (Q F q lam) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hr hsmall) hlarge
  have hQ : Q F q lam ≠ 0 := Complex.exp_ne_zero _
  have he := hp h (r : ℂ) (Q F q lam) r.ne_zero hQ hden
  obtain ⟨hsint, hsval⟩ := hp₀ r hr lam hlam h
  obtain ⟨haint, haval⟩ := hpA r hr lam h
  obtain ⟨hiint, _, _, hival⟩ := hpInf r hr lam hlam.1 h
  have hall := (hsint.union haint).union hiint
  rw [regions_union F q N, integrableOn_univ] at hall
  obtain ⟨hdisA, hdisInf⟩ := regions_disjoint F q N
  have hsum := setIntegral_union hdisInf (infinity_region_measurable F q N)
    (hsint.union haint) hiint
  rw [setIntegral_union hdisA hmA hsint haint] at hsum
  rw [regions_union F q N, setIntegral_univ] at hsum
  change H F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r lam h = _ at hsum
  rw [hsval, haval, hival] at hsum
  exact ⟨hall, hsum.trans he.symm⟩

end
end DedekindZetaZeroFree.KPActualResidueSources

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Cubic.RegularCompositionSpecialization
section






open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPActualResidueSources

open KPActualScalarBinding KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneRootParameter KPRankOneGeneric

noncomputable section

open scoped TensorProduct

 def Regular (a : ℂ) (f : RatFunc ℂ) : Prop := Polynomial.eval a f.denom ≠ 0
 lemma regular_zero (a : ℂ) : Regular a 0 := by simp [Regular]
private lemma regular_one (a : ℂ) : Regular a 1 := by simp [Regular]
 lemma regular_C (a c : ℂ) : Regular a (RatFunc.C c) := by simp [Regular]
private lemma regular_X (a : ℂ) : Regular a RatFunc.X := by simp [Regular]
 lemma regular_add {a : ℂ} {f g : RatFunc ℂ} (hf : Regular a f) (hg : Regular a g) :
    Regular a (f + g) := by
  intro h
  have H := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (RingHom.id ℂ) a
    (RatFunc.denom_add_dvd f g) (by simpa using h)
  simp [Polynomial.eval₂_mul, Polynomial.eval₂_id, mul_ne_zero hf hg] at H
 lemma regular_mul {a : ℂ} {f g : RatFunc ℂ} (hf : Regular a f) (hg : Regular a g) :
    Regular a (f * g) := by
  intro h
  have H := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (RingHom.id ℂ) a
    (RatFunc.denom_mul_dvd f g) (by simpa using h)
  simp [Polynomial.eval₂_mul, Polynomial.eval₂_id, mul_ne_zero hf hg] at H
private lemma regular_inv {a : ℂ} {f : RatFunc ℂ} (_hf : Regular a f)
    (hne : RatFunc.eval (RingHom.id ℂ) a f ≠ 0) : Regular a f⁻¹ := by
  intro h
  have H := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (RingHom.id ℂ) a
    (RatFunc.denom_inv_dvd f) (by simpa using h)
  apply hne
  simp [RatFunc.eval, H]
 lemma eval_mul' {a : ℂ} {f g : RatFunc ℂ} (hf : Regular a f) (hg : Regular a g) :
    RatFunc.eval (RingHom.id ℂ) a (f * g) =
      RatFunc.eval (RingHom.id ℂ) a f * RatFunc.eval (RingHom.id ℂ) a g := by
  apply RatFunc.eval_mul <;> simpa [Regular, Polynomial.eval₂_id] using ‹Regular a _›
private lemma eval_inv' {a : ℂ} {f : RatFunc ℂ} (hf : Regular a f)
    (hne : RatFunc.eval (RingHom.id ℂ) a f ≠ 0) :
    RatFunc.eval (RingHom.id ℂ) a f⁻¹ = (RatFunc.eval (RingHom.id ℂ) a f)⁻¹ := by
  have hf0 : f ≠ 0 := by intro h; simp [h] at hne
  apply (mul_left_cancel₀ hne)
  rw [← eval_mul' hf (regular_inv hf hne), mul_inv_cancel₀ hf0, RatFunc.eval_one,
    mul_inv_cancel₀ hne]
 def regularSpace (a : ℂ) : Submodule ℂ (RatFunc ℂ) where
  carrier := {f | Regular a f}
  zero_mem' := regular_zero a
  add_mem' := regular_add
  smul_mem' c f hf := by
    change Regular a (c • f)
    rw [RatFunc.smul_eq_C_mul]
    exact regular_mul (regular_C a c) hf
 def regularEval (a : ℂ) : regularSpace a →ₗ[ℂ] ℂ where
  toFun f := RatFunc.eval (RingHom.id ℂ) a f
  map_add' f g := by
    exact RatFunc.eval_add (RingHom.id ℂ) a f.property g.property
  map_smul' c f := by
    change RatFunc.eval (RingHom.id ℂ) a (c • f.val) = _
    rw [RatFunc.smul_eq_C_mul]
    rw [eval_mul' (regular_C a c) f.property, RatFunc.eval_C]
    rfl

private lemma exists_eval_linear (a : ℂ) : ∃ E : RatFunc ℂ →ₗ[ℂ] ℂ,
    ∀ f, Regular a f → E f = RatFunc.eval (RingHom.id ℂ) a f := by
  obtain ⟨E, hE⟩ := (regularEval a).exists_extend
  exact ⟨E, fun f hf => congrArg (fun L => L ⟨f, hf⟩) hE⟩
private lemma regular_neg {a : ℂ} {f : RatFunc ℂ} (hf : Regular a f) : Regular a (-f) := by
  simpa using regular_mul (regular_C a (-1)) hf
private lemma eval_neg' {a : ℂ} {f : RatFunc ℂ} (hf : Regular a f) :
    RatFunc.eval (RingHom.id ℂ) a (-f) = -RatFunc.eval (RingHom.id ℂ) a f := by
  have H := eval_mul' (regular_C a (-1)) hf
  rw [RatFunc.eval_C] at H
  simpa using H
private lemma regular_pow {a : ℂ} {f : RatFunc ℂ} (hf : Regular a f) (n : ℕ) :
    Regular a (f ^ n) := by
  induction n with
  | zero => simpa using regular_one a
  | succ n hn => simpa [pow_succ] using regular_mul hn hf
private lemma eval_pow' {a : ℂ} {f : RatFunc ℂ} (hf : Regular a f) (n : ℕ) :
    RatFunc.eval (RingHom.id ℂ) a (f ^ n) = RatFunc.eval (RingHom.id ℂ) a f ^ n := by
  induction n with
  | zero => simp
  | succ n hn => rw [pow_succ, eval_mul' (regular_pow hf n) hf, hn, pow_succ]
private lemma regular_zpow {a : ℂ} {f : RatFunc ℂ} (hf : Regular a f)
    (hne : RatFunc.eval (RingHom.id ℂ) a f ≠ 0) (n : ℤ) : Regular a (f ^ n) := by
  cases n with
  | ofNat n => simpa using regular_pow hf n
  | negSucc n => simpa [zpow_negSucc, ← inv_pow] using regular_pow (regular_inv hf hne) (n + 1)
private lemma eval_zpow' {a : ℂ} {f : RatFunc ℂ} (hf : Regular a f)
    (hne : RatFunc.eval (RingHom.id ℂ) a f ≠ 0) (n : ℤ) :
    RatFunc.eval (RingHom.id ℂ) a (f ^ n) = RatFunc.eval (RingHom.id ℂ) a f ^ n := by
  cases n with
  | ofNat n => simpa using eval_pow' hf n
  | negSucc n =>
      simpa [zpow_negSucc, ← inv_pow, eval_inv' hf hne] using
        (eval_pow' (regular_inv hf hne) (n + 1))

private lemma specialize_scalar {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W]
    (p : ℤ →₀ (V →ₗ[ℂ] W)) (q : ℤ →₀ (W →ₗ[ℂ] V))
    (a b : ℤ → RatFunc ℂ) (c : RatFunc ℂ) (z : ℂ)
    (ha : ∀ n, Regular z (a n)) (hb : ∀ n, Regular z (b n)) (hc : Regular z c)
    (h : (q.sum fun n M => b n • M.baseChange (RatFunc ℂ)).comp
      (p.sum fun n M => a n • M.baseChange (RatFunc ℂ)) = c • LinearMap.id) :
    (q.sum fun n M => RatFunc.eval (RingHom.id ℂ) z (b n) • M).comp
      (p.sum fun n M => RatFunc.eval (RingHom.id ℂ) z (a n) • M) =
      RatFunc.eval (RingHom.id ℂ) z c • LinearMap.id := by
  obtain ⟨E, hE⟩ := exists_eval_linear z
  let L : RatFunc ℂ ⊗[ℂ] V →ₗ[ℂ] V :=
    (TensorProduct.lid ℂ V).toLinearMap.comp (TensorProduct.map E LinearMap.id)
  have hL (f : RatFunc ℂ) (v : V) : L (f ⊗ₜ[ℂ] v) = E f • v := by simp [L]
  ext v
  have H := congrArg (fun M => L (M ((1 : RatFunc ℂ) ⊗ₜ[ℂ] v))) h
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Finsupp.sum, LinearMap.sum_apply, map_sum, LinearMap.baseChange_tmul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one] at H
  simp only [hL] at H
  simp_rw [hE _ (regular_mul (hb _) (ha _)), eval_mul' (hb _) (ha _)] at H
  rw [hE c hc] at H
  simpa only [LinearMap.comp_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, mul_comm] using H

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

private lemma denominator_regular_eval
    (α s w : ℂ) (hroot : α * w = r (KPExceptionalRaw.LocalField F q) s)
    (ε : Sign) :
    Regular w (rationalDenominator (KPExceptionalRaw.LocalField F q) ε
      (RatFunc.C α * RatFunc.X)) ∧
    RatFunc.eval (RingHom.id ℂ) w
      (rationalDenominator (KPExceptionalRaw.LocalField F q) ε
        (RatFunc.C α * RatFunc.X)) =
      denominator (KPExceptionalRaw.LocalField F q) ε s := by
  let K := KPExceptionalRaw.LocalField F q
  let v : RatFunc ℂ := RatFunc.C α * RatFunc.X
  have hv : Regular w v := regular_mul (regular_C w α) (regular_X w)
  have he : RatFunc.eval (RingHom.id ℂ) w v = r K s := by
    rw [eval_mul' (regular_C w α) (regular_X w), RatFunc.eval_C, RatFunc.eval_X]
    exact hroot
  have hx : RatFunc.eval (RingHom.id ℂ) w v ≠ 0 := by
    rw [he]
    exact Complex.exp_ne_zero _
  have hinv := regular_inv hv hx
  have epow := eval_pow' hv 6
  have einvpow := eval_pow' hinv 6
  cases ε <;> unfold rationalDenominator denominator
  · simp only [ite_true]
    have hr := regular_mul (regular_C w (residueCardinality K : ℂ)⁻¹)
      (regular_pow hv 6)
    refine ⟨by simpa only [sub_eq_add_neg] using regular_add (regular_one _) (regular_neg hr), ?_⟩
    rw [sub_eq_add_neg, RatFunc.eval_add (RingHom.id ℂ) w
      (regular_one _) (regular_neg hr), eval_neg' hr,
      eval_mul' (regular_C _ _) (regular_pow hv 6), epow, he]
    simp only [RatFunc.eval_C, RatFunc.eval_one, RingHom.id_apply,
      t, sub_eq_add_neg]
    rfl
  · simp only [show Sign.minus ≠ Sign.plus from by decide, ite_false]
    have hr := regular_mul (regular_C w (residueCardinality K : ℂ))
      (regular_pow hinv 6)
    refine ⟨by simpa only [sub_eq_add_neg] using regular_add (regular_one _) (regular_neg hr), ?_⟩
    rw [sub_eq_add_neg, RatFunc.eval_add (RingHom.id ℂ) w
      (regular_one _) (regular_neg hr), eval_neg' hr,
      eval_mul' (regular_C _ _) (regular_pow hinv 6), einvpow,
      eval_inv' hv hx, he]
    simp only [RatFunc.eval_C, RatFunc.eval_one, RingHom.id_apply, sub_eq_add_neg]
    rfl

private lemma coefficient_regular_eval
    (α s w : ℂ) (hroot : α * w = r (KPExceptionalRaw.LocalField F q) s)
    (ε : Sign) (hd : denominator (KPExceptionalRaw.LocalField F q) ε s ≠ 0)
    (n : ℤ) :
    Regular w
      ((rationalDenominator (KPExceptionalRaw.LocalField F q) ε
          (RatFunc.C α * RatFunc.X))⁻¹ *
        (if ε = .plus then RatFunc.C α * RatFunc.X
          else (RatFunc.C α * RatFunc.X)⁻¹) ^ n) ∧
    RatFunc.eval (RingHom.id ℂ) w
      ((rationalDenominator (KPExceptionalRaw.LocalField F q) ε
          (RatFunc.C α * RatFunc.X))⁻¹ *
        (if ε = .plus then RatFunc.C α * RatFunc.X
          else (RatFunc.C α * RatFunc.X)⁻¹) ^ n) =
      (denominator (KPExceptionalRaw.LocalField F q) ε s)⁻¹ *
        (evaluationUnit (KPExceptionalRaw.LocalField F q) ε s : ℂ) ^ n := by
  let K := KPExceptionalRaw.LocalField F q
  let v : RatFunc ℂ := RatFunc.C α * RatFunc.X
  have hv : Regular w v := regular_mul (regular_C w α) (regular_X w)
  have he : RatFunc.eval (RingHom.id ℂ) w v = r K s := by
    rw [eval_mul' (regular_C w α) (regular_X w), RatFunc.eval_C, RatFunc.eval_X]
    exact hroot
  have hx : RatFunc.eval (RingHom.id ℂ) w v ≠ 0 := by
    rw [he]
    exact Complex.exp_ne_zero _
  have hde := denominator_regular_eval F q α s w hroot ε
  have hdn : RatFunc.eval (RingHom.id ℂ) w
      (rationalDenominator K ε v) ≠ 0 := hde.2 ▸ hd
  have hf : Regular w (if ε = .plus then v else v⁻¹) := by
    split_ifs <;> first | exact hv | exact regular_inv hv hx
  have hfe : RatFunc.eval (RingHom.id ℂ) w (if ε = .plus then v else v⁻¹) =
      (evaluationUnit K ε s : ℂ) := by
    cases ε <;> simp [evaluationUnit, rUnit, eval_inv' hv hx, he] <;> rfl
  have hfn : RatFunc.eval (RingHom.id ℂ) w (if ε = .plus then v else v⁻¹) ≠ 0 := by
    rw [hfe]
    exact Units.ne_zero _
  refine ⟨regular_mul (regular_inv hde.1 hdn) (regular_zpow hf hfn n), ?_⟩
  rw [eval_mul' (regular_inv hde.1 hdn) (regular_zpow hf hfn n),
    eval_inv' hde.1 hdn, eval_zpow' hf hfn n, hde.2, hfe]

set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency false in

theorem actual_level_composition_specialize_regular
    (S : ActualKPBinding F ζ hζ q) (P : Polarization S.heisenberg)
    (dx : Measure (KPExceptionalRaw.LocalField F q)) [dx.IsAddHaarMeasure]
    (J : CompactOpenLevel (KPExceptionalRaw.ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (KPExceptionalRaw.ActualCover F ζ hζ q)) ≤
      S.iwasawa.compact.toOpenSubgroup)
    (α : ℂ)
    (hα : α ^ 6 = (residueCardinality (KPExceptionalRaw.LocalField F q) : ℂ))
    (pplus : LevelLaurentOperator (KPExceptionalRaw.LocalField F q)
      S.borel P S.iwasawa J .plus)
    (pminus : LevelLaurentOperator (KPExceptionalRaw.LocalField F q)
      S.borel P S.iwasawa J .minus)
    (C : RatFunc ℂ) (ε : Sign) (s w : ℂ)
    (hw : w ≠ 0) (hroot : α * w = r (KPExceptionalRaw.LocalField F q) s)
    (hdplus : denominator (KPExceptionalRaw.LocalField F q) .plus s ≠ 0)
    (hdminus : denominator (KPExceptionalRaw.LocalField F q) .minus s ≠ 0)
    (hC : C.denom.eval w ≠ 0)
    (hcomp :
      if ε = .plus then
        (rationalStandard (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J
            .minus pminus (RatFunc.C α * RatFunc.X)).comp
          (rationalStandard (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J
            .plus pplus (RatFunc.C α * RatFunc.X)) = C • LinearMap.id
      else
        (rationalStandard (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J
            .plus pplus (RatFunc.C α * RatFunc.X)).comp
          (rationalStandard (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J
            .minus pminus (RatFunc.C α * RatFunc.X)) = C • LinearMap.id) :
    if ε = .plus then
      (continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J
          .minus pminus s).comp
        (continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J
          .plus pplus s) = RatFunc.eval (RingHom.id ℂ) w C • LinearMap.id
    else
      (continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J
          .plus pplus s).comp
        (continuedLevel (KPExceptionalRaw.LocalField F q) S.borel P S.iwasawa J
          .minus pminus s) = RatFunc.eval (RingHom.id ℂ) w C • LinearMap.id := by
  cases ε
  · simp only [ite_true] at hcomp ⊢
    have h := hcomp
    dsimp only [LevelLaurentOperator, sourceSign, targetSign, id_eq] at pplus pminus
    dsimp only [rationalLevel, sourceSign, targetSign, id_eq] at h
    let K := KPExceptionalRaw.LocalField F q
    let v : RatFunc ℂ := RatFunc.C α * RatFunc.X
    let a : ℤ → RatFunc ℂ := fun n => (rationalDenominator K .plus v)⁻¹ * v ^ n
    let b : ℤ → RatFunc ℂ := fun n => (rationalDenominator K .minus v)⁻¹ * v⁻¹ ^ n
    have ha (n : ℤ) : Regular w (a n) :=
      (coefficient_regular_eval F q α s w hroot .plus hdplus n).1
    have hb (n : ℤ) : Regular w (b n) :=
      (coefficient_regular_eval F q α s w hroot .minus hdminus n).1
    have H := @specialize_scalar
      (compactLevel S.borel P S.iwasawa .plus J)
      (compactLevel S.borel P S.iwasawa .minus J)
      inferInstance inferInstance inferInstance inferInstance
      pplus pminus a b C w ha hb hC ?_
    · dsimp only [continuedLevel, sourceSign, targetSign, id_eq, evaluate] at ⊢
      have ea (n : ℤ) : RatFunc.eval (RingHom.id ℂ) w (a n) =
          (denominator K .plus s)⁻¹ * (evaluationUnit K .plus s : ℂ) ^ n :=
          (coefficient_regular_eval F q α s w hroot .plus hdplus n).2
      have eb (n : ℤ) : RatFunc.eval (RingHom.id ℂ) w (b n) =
          (denominator K .minus s)⁻¹ * (evaluationUnit K .minus s : ℂ) ^ n :=
          (coefficient_regular_eval F q α s w hroot .minus hdminus n).2
      apply LinearMap.ext
      intro x
      have Hx := congrArg (fun M => M x) H
      simpa only [ea, eb, Finsupp.sum, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, map_sum, map_smul, Finset.smul_sum, smul_smul] using Hx
    · simp only [rationalStandard, Finsupp.sum, Finset.smul_sum,
        smul_smul, ite_true, ite_eq_right (show Sign.minus ≠ Sign.plus from by decide)] at h
      change _ = _ at h
      convert h using 1
      simp only [Finsupp.sum, a, b]
      rfl
  · simp only [show Sign.minus ≠ Sign.plus from by decide, ite_false] at hcomp ⊢
    have h := hcomp
    dsimp only [LevelLaurentOperator, sourceSign, targetSign, id_eq] at pplus pminus
    dsimp only [rationalLevel, sourceSign, targetSign, id_eq] at h
    let K := KPExceptionalRaw.LocalField F q
    let v : RatFunc ℂ := RatFunc.C α * RatFunc.X
    let a : ℤ → RatFunc ℂ := fun n => (rationalDenominator K .plus v)⁻¹ * v ^ n
    let b : ℤ → RatFunc ℂ := fun n => (rationalDenominator K .minus v)⁻¹ * v⁻¹ ^ n
    have ha (n : ℤ) : Regular w (a n) :=
      (coefficient_regular_eval F q α s w hroot .plus hdplus n).1
    have hb (n : ℤ) : Regular w (b n) :=
      (coefficient_regular_eval F q α s w hroot .minus hdminus n).1
    have H := @specialize_scalar
      (compactLevel S.borel P S.iwasawa .minus J)
      (compactLevel S.borel P S.iwasawa .plus J)
      inferInstance inferInstance inferInstance inferInstance
      pminus pplus b a C w hb ha hC ?_
    · dsimp only [continuedLevel, sourceSign, targetSign, id_eq, evaluate] at ⊢
      have ea (n : ℤ) : RatFunc.eval (RingHom.id ℂ) w (a n) =
          (denominator K .plus s)⁻¹ * (evaluationUnit K .plus s : ℂ) ^ n :=
          (coefficient_regular_eval F q α s w hroot .plus hdplus n).2
      have eb (n : ℤ) : RatFunc.eval (RingHom.id ℂ) w (b n) =
          (denominator K .minus s)⁻¹ * (evaluationUnit K .minus s : ℂ) ^ n :=
          (coefficient_regular_eval F q α s w hroot .minus hdminus n).2
      apply LinearMap.ext
      intro x
      have Hx := congrArg (fun M => M x) H
      simpa only [ea, eb, Finsupp.sum, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, map_sum, map_smul, Finset.smul_sum, smul_smul] using Hx
    · simp only [rationalStandard, Finsupp.sum, Finset.smul_sum,
        smul_smul, ite_true, ite_eq_right (show Sign.minus ≠ Sign.plus from by decide)] at h
      change _ = _ at h
      convert h using 1
      simp only [Finsupp.sum, a, b]
      rfl

end
end DedekindZetaZeroFree.KPActualResidueSources

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Tame.NormalizedCompactBruhatTests
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteralMass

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

theorem eventual_base_minus_test_exists
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∃ f : scalarSections F ζ hζ q S P hP .minus,
      IsMinusTest F ζ hζ q S P hP (diagonalLift F ζ hζ q π (0, 0)) m f := by
  obtain ⟨m₀, hm₀⟩ :=
    KPTameJacquetBruhatTests.BruhatGeometry.eventually_actual_raw_bruhat_geometry
      F ζ hζ q S P hP htame π hπ .minus
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨K, hK, _hcompact, hweyl, hdescent, _⟩ := hm₀ m hm
  obtain ⟨test, htest⟩ :=
    KPTameJacquetBruhatTests.BruhatScalarTests.scalar_characteristic_sections
      F ζ hζ q S P hP .minus π m K hK hweyl hdescent
  have heta : KPTameJacquetBruhatTests.Raw.eta F ζ hζ q π (0 : Fin 3) =
      diagonalLift F ζ hζ q π (0, 0) := by
    simp [KPTameJacquetBruhatTests.Raw.eta, eta, diagonalLift,
      KPPGLLocalCover.A, KPStandardLocalRootLifts.A]
  have h1 : (1 : ActualCover F ζ hζ q) ∈ splitCongruenceSet F ζ hζ q m := by
    refine ⟨1, ?_⟩
    show KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inr q) (1 : KPLocalCube.LocalGL2 F q)) = 1
    rw [show KPLocalCover.sectionMap F ζ hζ (Sum.inr q)
      (1 : KPLocalCube.LocalGL2 F q) = 1 from rfl, map_one]
  refine ⟨test 0, (htest.1 0).1, ?_, ?_⟩
  · intro g hg
    obtain ⟨b, k, hk, rfl⟩ := (htest.1 0).2 hg
    exact ⟨b, k, hk, by rw [heta]⟩
  · have h := htest.2.2 0 (1 : ActualCover F ζ hζ q) h1
    rw [← heta]
    simpa using h

end DedekindZetaZeroFree.KPTameTransposeLiteralMass

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.CubicShellSupportAndIntegrability
section







section

noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeBaseChart.CompactProfiles
open MeasureTheory Set
open scoped Classical

theorem integrable_prod_restrict_of_locallyConstant_profiles
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (C : Set X) (hC : IsCompact C) (hCm : MeasurableSet C)
    [IsFiniteMeasure (μ.restrict C)]
    (f : X → Y → ℂ) (hf : IsLocallyConstant f)
    (hi : ∀ x ∈ C, Integrable (f x) ν) :
    Integrable (fun p : X × Y => f p.1 p.2) ((μ.restrict C).prod ν) := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let R := f '' C
  have hR : R.Finite := by
    have h := (hf.comp_continuous (continuous_subtype_val : Continuous (Subtype.val : C → X))).range_finite
    simpa only [range_comp, Subtype.range_coe] using h
  letI : Fintype R := hR.fintype
  let A : R → X → ℂ := fun r => {x | f x = r.val}.indicator (fun _ => 1)
  have hA : ∀ r, Integrable (A r) (μ.restrict C) := by
    intro r
    exact (integrable_const (1 : ℂ)).indicator (hf.isOpen_fiber r.val).measurableSet
  have hB : ∀ r : R, Integrable r.val ν := by
    intro r
    obtain ⟨x, hxC, hx⟩ := r.property
    simpa only [hx] using hi x hxC
  have hs : Integrable (fun p : X × Y => ∑ r : R, A r p.1 * r.val p.2)
      ((μ.restrict C).prod ν) := by
    exact integrable_finsetSum Finset.univ (fun r _ => (hA r).mul_prod (hB r))
  apply hs.congr
  have hmem : ∀ᵐ p : X × Y ∂((μ.restrict C).prod ν), p.1 ∈ C := by
    apply (Measure.ae_prod_iff_ae_ae (hCm.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem hCm] with x hx
    exact Filter.Eventually.of_forall (fun _ => hx)
  filter_upwards [hmem] with p hp
  let r : R := ⟨f p.1, ⟨p.1, hp, rfl⟩⟩
  rw [Finset.sum_eq_single r]
  · simp [A, r]
  · intro b _ hbr
    have hne : f p.1 ≠ b.val := by
      intro he
      apply hbr
      exact Subtype.ext he.symm
    simp [A, hne]
  · simp

end DedekindZetaZeroFree.KPTameTransposeBaseChart.CompactProfiles

end

end

section
noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeBaseChart.ActualJoint
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality KPTameTransposeKernelUnfolding
open KPTameValuationCoordinates KPRankOneShellContinuation KPTameTransposeLiteral
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)

include S P in
private theorem root_continuous :
    Continuous (KPPGLLocalCover.N F ζ hζ (Sum.inr q)) := by
  have he : KPPGLLocalCover.N F ζ hζ (Sum.inr q) =
      fun t => (S.borel.upperRoot (Multiplicative.ofAdd t) : ActualCover F ζ hζ q) := by
    funext t
    exact ((S.openCell P).upper_eq t).symm
  rw [he]
  exact continuous_subtype_val.comp (S.borel.upperRoot_continuous.comp continuous_ofAdd)

private theorem section_profiles_locallyConstant
    (π : (LocalField F q)ˣ) (s : ℂ)
    (f : sectionSpace S.borel P .minus (sourceParameter .minus s)) :
    IsLocallyConstant (fun x : LocalField F q => fun u : LocalField F q =>
      (f.val (kernelW (LocalField F q) S.borel .minus *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
        (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x))).val 1) := by
  obtain ⟨J, hJ⟩ := f.property.2
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous (fun y =>
      (KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)⁻¹ *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) y) :=
    continuous_const.mul (root_continuous F ζ hζ q S P)
  have hn : ∀ᶠ y in nhds x,
      (KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)⁻¹ *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) y ∈ J :=
    hc.continuousAt.preimage_mem_nhds (by simpa using J.isOpen.mem_nhds J.one_mem)
  filter_upwards [hn] with y hy
  funext u
  have he := congrFun (hJ _ hy) (kernelW (LocalField F q) S.borel .minus *
    KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
      (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x))
  have he' := congrArg (fun v : InducedModule P => v.val 1) he
  change (f.val ((_ * (_ * KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)) *
    ((KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)⁻¹ *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) y))).val 1 = _ at he'
  simpa only [mul_assoc, mul_inv_cancel_left] using he'

private theorem section_fiber_integrable
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (s : ℂ) (hs : convergenceHalfPlane .minus s)
    (f : sectionSpace S.borel P .minus (sourceParameter .minus s))
    (g : ActualCover F ζ hζ q) :
    Integrable (fun u : LocalField F q =>
      (f.val (kernelW (LocalField F q) S.borel .minus *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) u * g)).val 1) μ := by
  let O : TopologicalSpace.PositiveCompacts (LocalField F q) :=
    ⟨⟨((valuation (LocalField F q)).integer : Set (LocalField F q)),
      IsNonarchimedeanLocalField.isCompact_closedBall (LocalField F q) 1⟩,
      by rw [(valuation (LocalField F q)).isOpen_integer.interior_eq]; exact ⟨0, by simp⟩⟩
  let ν := Measure.addHaarMeasure O
  have hν : ν ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1 :=
    Measure.addHaarMeasure_self
  have hi := KPRankOneShellRepair.actual_section_integrable
    F ζ hζ q S P ν hν π hπ .minus s hs f g 1
  have he : (fun u : LocalField F q =>
      (f.val (kernelW (LocalField F q) S.borel .minus *
        S.borel.upperRoot (Multiplicative.ofAdd u) * g)).val 1) =
      (fun u : LocalField F q =>
      (f.val (kernelW (LocalField F q) S.borel .minus *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) u * g)).val 1) := by
    funext u
    rw [(S.openCell P).upper_eq]
    rfl
  rw [he] at hi
  rw [Measure.addHaarMeasure_unique μ O]
  exact hi.smul_measure O.isCompact.measure_lt_top.ne

theorem eventual_baseChart_joint_integrable
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ s : ℂ, convergenceHalfPlane .minus s →
      Integrable (fun z : LocalField F q × LocalField F q =>
        chartDeformedScalar F ζ hζ q S P hP
          (diagonalLift F ζ hζ q π (0, 0)) m s
          (kernelW (LocalField F q) S.borel .minus *
            KPPGLLocalCover.N F ζ hζ (Sum.inr q) z.2 *
            (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
              KPPGLLocalCover.N F ζ hζ (Sum.inr q) z.1)))
        ((μ.restrict (lowShell F q)).prod μ) := by
  obtain ⟨M₁, hM₁⟩ := KPTameTransposeLiteralMass.eventual_base_minus_test_exists
    F ζ hζ q S P hP htame π hπ
  obtain ⟨M₂, hM₂⟩ := eventual_minusTest_eq_chartDeformedScalar
    F ζ hζ q S P hP htame π hπ
  refine ⟨max M₁ M₂, fun m hm s hs => ?_⟩
  obtain ⟨f, hf⟩ := hM₁ m (le_trans (le_max_left _ _) hm)
  let fₛ := deformedTest F ζ hζ q S P hP f s
  have hC : IsCompact (lowShell F q) :=
    IsNonarchimedeanLocalField.isCompact_closedBall (LocalField F q) 1
  have hCm : MeasurableSet (lowShell F q) :=
    (valuation (LocalField F q)).isOpen_integer.measurableSet
  letI : IsFiniteMeasure (μ.restrict (lowShell F q)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hC.measure_lt_top⟩
  have hi := CompactProfiles.integrable_prod_restrict_of_locallyConstant_profiles
    μ μ (lowShell F q) hC hCm _
    (section_profiles_locallyConstant F ζ hζ q S P π s fₛ)
    (fun x _ => section_fiber_integrable F ζ hζ q S P μ π hπ s hs fₛ
      (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x))
  convert hi using 1
  funext z
  exact (hM₂ m (le_trans (le_max_right _ _) hm) _ f hf s _).symm

end DedekindZetaZeroFree.KPTameTransposeBaseChart.ActualJoint

end

end

section
noncomputable section

namespace DedekindZetaZeroFree.KPTameTransposeBaseChart.AugmentationSteps.CubeShell

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates KPRankOneShellContinuation
open KPTameTransposeLiteral

def expandingReverseCubeShell (F : Type) [Field F] [NumberField F]
    (q : HeightOneSpectrum (𝓞 F)) (k : ℕ) : Set (LocalField F q) :=
  {u | IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) u) = WithZero.exp (3 * (k : ℤ))}

theorem lower_row_constraint {K : Type*} [Field K]
    (B k : GL (Fin 2) K) (u x : K) (hB10 : B 1 0 = 0)
    (hB11 : B 1 1 ≠ 0) (hk11 : k 1 1 ≠ 0)
    (h : Matrix.ProjGenLinGroup.mk
      (KubotaRankTwo.w K * KubotaRankTwo.n K u *
        KPStandardLocalRootLifts.weylSwap K * KubotaRankTwo.n K x) =
      Matrix.ProjGenLinGroup.mk (B * k * KPStandardLocalRootLifts.weylSwap K)) :
    u ≠ 0 ∧ x + u⁻¹ = k 1 0 / k 1 1 := by
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  have h10 := congrArg (fun g : GL (Fin 2) K => g 1 0) hc
  have h11 := congrArg (fun g : GL (Fin 2) K => g 1 1) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two, KubotaRankTwo.w,
    KubotaRankTwo.n, KPStandardLocalRootLifts.weylSwap,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal_apply,
    hB10] at h10 h11
  have hu : u ≠ 0 := by
    intro hu
    rw [hu, zero_mul] at h10
    exact mul_ne_zero hB11 hk11 h10.symm
  refine ⟨hu, ?_⟩
  have he : (1 + u * x) * k 1 1 = u * k 1 0 := by
    apply mul_left_cancel₀ hB11
    calc
      _ = (1 + u * x) * (B 1 1 * k 1 1) := by ring
      _ = (1 + u * x) * (u * (c : K)) := by rw [h10]
      _ = u * ((1 + u * x) * (c : K)) := by ring
      _ = _ := by rw [add_comm 1 (u * x), h11]; ring
  apply (eq_div_iff hk11).mpr
  apply mul_left_cancel₀ hu
  calc
    _ = (1 + u * x) * k 1 1 := by field_simp; ring
    _ = _ := he

theorem actual_support_lower_row
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (π : (LocalField F q)ˣ) (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m)
    (u x : LocalField F q)
    (hg : kernelW (LocalField F q) S.borel .minus *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
        (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) ∈
      testSupport F ζ hζ q S P (diagonalLift F ζ hζ q π (0, 0)) m) :
    u ≠ 0 ∧ ∃ k : KPLocalCube.Gamma F q m,
      x + u⁻¹ = k.val 1 0 / k.val 1 1 := by
  obtain ⟨b, k, hk, hg⟩ := hg
  obtain ⟨k, rfl⟩ := hk
  obtain ⟨t, ht⟩ := S.borel.borel_decomposition (inBorel F ζ hζ q S P b)
  let B : GL (Fin 2) (LocalField F q) :=
    KubotaRankTwo.d (LocalField F q) (S.borel.coordinate (retractL F ζ hζ q S P b)) 1 *
      KubotaRankTwo.n (LocalField F q) t.toAdd
  have pb : S.borel.projection b.val = Matrix.ProjGenLinGroup.mk B := by
    have he : (inBorel F ζ hζ q S P b).val =
        (S.borel.torus (S.borel.retract (inBorel F ζ hζ q S P b)) : ActualCover F ζ hζ q) *
          (S.borel.upperRoot t : ActualCover F ζ hζ q) := congrArg Subtype.val ht
    change S.borel.projection ((inBorel F ζ hζ q S P b).val) = _
    rw [he, map_mul, S.borel.torus_projection, S.borel.upperRoot_projection, map_mul]
    rfl
  have pa : S.borel.projection (diagonalLift F ζ hζ q π (0, 0)) = 1 := by
    rw [diagonalLift]
    rw [(S.openCell P).projection_eq]
    have hd : KubotaRankTwo.d (LocalField F q) 1 1 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [KubotaRankTwo.d]
    simp [hd]
  have pe : S.borel.projection (eta F ζ hζ q π (0 : Fin 3)) = 1 := by
    have pp : S.borel.projection (eta F ζ hζ q π (0 : Fin 3)) =
        Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d (LocalField F q) (π ^ (0 : Fin 3).val) 1) :=
      (S.openCell P).projection_eq _
    rw [pp]
    have hd : KubotaRankTwo.d (LocalField F q) 1 1 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [KubotaRankTwo.d]
    simp [hd]
  have pw : S.borel.projection (KPPGLLocalCover.W F ζ hζ (Sum.inr q)) =
      Matrix.ProjGenLinGroup.mk (KPStandardLocalRootLifts.weylSwap (LocalField F q)) :=
    (S.openCell P).projection_eq _
  have pn (z : LocalField F q) : S.borel.projection (KPPGLLocalCover.N F ζ hζ (Sum.inr q) z) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n (LocalField F q) z) :=
    (S.openCell P).projection_eq _
  have pk : S.borel.projection (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inr q) k.val)) = Matrix.ProjGenLinGroup.mk k.val :=
    (S.openCell P).projection_eq _
  have pkw : S.borel.projection (kernelW (LocalField F q) S.borel .minus) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w (LocalField F q)) := by
    rw [kernelW, (S.openCell P).weyl_eq, KPRankOneOpenCellKernel.signedWeyl,
      (S.openCell P).projection_eq, KPRankOneOpenCellKernel.signedWeyl_matrix]
  have hp := congrArg S.borel.projection hg
  simp only [map_mul, pb, pa, pe, pw, pn, pk, pkw, mul_one, one_mul] at hp
  have hp' : Matrix.ProjGenLinGroup.mk
      (KubotaRankTwo.w (LocalField F q) * KubotaRankTwo.n (LocalField F q) u *
        KPStandardLocalRootLifts.weylSwap (LocalField F q) * KubotaRankTwo.n (LocalField F q) x) =
      Matrix.ProjGenLinGroup.mk (B * k.val * KPStandardLocalRootLifts.weylSwap (LocalField F q)) := by
    simpa only [map_mul, mul_assoc] using hp
  have hB10 : B 1 0 = 0 := by
    simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hB11 : B 1 1 ≠ 0 := by
    simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hk11 : k.val 1 1 ≠ 0 := by
    obtain ⟨r, hr⟩ := (hm.2 k.val k.property).1 1
    rw [← hr]
    exact pow_ne_zero _ r.ne_zero
  obtain ⟨hu, he⟩ := lower_row_constraint B k.val u x hB10 hB11 hk11 hp'
  exact ⟨hu, k, he⟩

theorem actual_support_residual_in_ideal
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (π : (LocalField F q)ˣ) (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m)
    (u x : LocalField F q)
    (hg : kernelW (LocalField F q) S.borel .minus *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
        (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) ∈
      testSupport F ζ hζ q S P (diagonalLift F ζ hζ q π (0, 0)) m) :
    u ≠ 0 ∧ ∃ y : KPLocalCube.LocalIntegers F q,
      y ∈ KPLocalCube.maximalIdeal F q ^ m ∧ (y : LocalField F q) = x + u⁻¹ := by
  obtain ⟨hu, k, hk⟩ := actual_support_lower_row F ζ hζ q S P π m hm u x hg
  obtain ⟨k₀, hk₀, he₀⟩ := k.property
  have hentries := (KPLocalCube.mem_integerCongruence_iff F q m k₀).mp hk₀
  have h11ideal : k₀ 1 1 - 1 ∈ KPLocalCube.maximalIdeal F q ^ m := by
    simpa using hentries 1 1
  have h10ideal : k₀ 1 0 ∈ KPLocalCube.maximalIdeal F q ^ m := by
    simpa using hentries 1 0
  have hisunit : IsUnit (k₀ 1 1) := by
    apply IsLocalRing.isUnit_of_mem_nonunits_one_sub_self
    have hmem : k₀ 1 1 - 1 ∈ KPLocalCube.maximalIdeal F q :=
      Ideal.pow_le_self (by have := hm.1; omega) h11ideal
    change 1 - k₀ 1 1 ∈ KPLocalCube.maximalIdeal F q
    simpa only [neg_sub] using (KPLocalCube.maximalIdeal F q).neg_mem hmem
  obtain ⟨v, hv⟩ := hisunit
  let y : KPLocalCube.LocalIntegers F q := k₀ 1 0 * (↑v⁻¹)
  refine ⟨hu, y, (KPLocalCube.maximalIdeal F q ^ m).mul_mem_right _ h10ideal, ?_⟩
  rw [hk]
  have hratio : k.val 1 0 / k.val 1 1 =
      (k₀ 1 0 : LocalField F q) / (k₀ 1 1 : LocalField F q) := by
    rw [← he₀]
    rfl
  rw [hratio, ← hv]
  change ((k₀ 1 0 * (↑v⁻¹) : KPLocalCube.LocalIntegers F q) : LocalField F q) = _
  change (k₀ 1 0 : LocalField F q) * ((↑v⁻¹ : KPLocalCube.LocalIntegers F q) : LocalField F q) = _
  have hvinv : ((↑v⁻¹ : KPLocalCube.LocalIntegers F q) : LocalField F q) = ((v : KPLocalCube.LocalIntegers F q) : LocalField F q)⁻¹ := by
    exact Units.val_inv_eq_inv_val (Units.map (KPLocalCube.LocalIntegers F q).subtype.toMonoidHom v)
  rw [hvinv, div_eq_mul_inv]

theorem actual_support_inverse_mem_lowShell
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (π : (LocalField F q)ˣ) (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m)
    (u x : LocalField F q) (hx : x ∈ lowShell F q)
    (hg : kernelW (LocalField F q) S.borel .minus *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
        (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) ∈
      testSupport F ζ hζ q S P (diagonalLift F ζ hζ q π (0, 0)) m) :
    u ≠ 0 ∧ u⁻¹ ∈ lowShell F q := by
  obtain ⟨hu, y, _, hy⟩ := actual_support_residual_in_ideal F ζ hζ q S P π m hm u x hg
  have hys : (y : LocalField F q) ∈ lowShell F q := y.property
  have hsub := (valuation (LocalField F q)).integer.sub_mem hys hx
  rw [hy] at hsub
  refine ⟨hu, ?_⟩
  change u⁻¹ ∈ (valuation (LocalField F q)).integer
  simpa only [add_sub_cancel_left] using hsub

private theorem unitCubeClasses_exponent_dvd
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (u : Kˣ)
    (hu : QuotientGroup.mk' (CubicCharacters.cubes Kˣ) u ∈
      unitCubeClasses K) : 3 ∣ KPCubicExpansion.valuationExponent K u := by
  obtain ⟨y, hy, he⟩ := hu
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hy
  obtain ⟨z, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hb
  have hdiff : (KPRamifiedBeta.unitsInclusion K z * t ^ 3) / u ∈
      CubicCharacters.cubes Kˣ := (QuotientGroup.eq_iff_div_mem).mp he
  obtain ⟨r, hr⟩ := hdiff
  change r ^ 3 = _ at hr
  have hh := congrArg (KPCubicExpansion.valuationExponent K) hr
  have hu0 : KPCubicExpansion.valuationExponent K (KPRamifiedBeta.unitsInclusion K z) = 0 :=
    KPCubicExpansion.valuationExponent_unit z
  simp only [div_eq_mul_inv, KPCubicExpansion.valuationExponent_mul, hu0, zero_add] at hh
  rw [← zpow_natCast r 3, KPCubicExpansion.valuationExponent_zpow,
    ← zpow_natCast t 3, KPCubicExpansion.valuationExponent_zpow,
    ← zpow_neg_one u, KPCubicExpansion.valuationExponent_zpow] at hh
  refine ⟨KPCubicExpansion.valuationExponent K t - KPCubicExpansion.valuationExponent K r, ?_⟩
  omega

private theorem tame_base_borel_exponent_dvd
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P) (b : BL F ζ hζ q S P) :
    3 ∣ KPCubicExpansion.valuationExponent (LocalField F q)
      (S.borel.coordinate (retractL F ζ hζ q S P b)) := by
  apply unitCubeClasses_exponent_dvd
  change QuotientGroup.mk (S.borel.coordinate (retractL F ζ hζ q S P b)) ∈ _
  rw [← S.cube_class, ← hP]
  exact ⟨S.heisenberg.π (retractL F ζ hζ q S P b),
    (retractL F ζ hζ q S P b).property, rfl⟩

private theorem actual_base_support_exponent_dvd
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (π : (LocalField F q)ˣ) (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m)
    (u : (LocalField F q)ˣ) (x : LocalField F q)
    (hg : kernelW (LocalField F q) S.borel .minus *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
      (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) ∈
      testSupport F ζ hζ q S P (diagonalLift F ζ hζ q π (0, 0)) m) :
    3 ∣ KPCubicExpansion.valuationExponent (LocalField F q) u := by
  obtain ⟨b, k, hk, hg⟩ := hg
  obtain ⟨k, rfl⟩ := hk
  obtain ⟨t, ht⟩ := S.borel.borel_decomposition (inBorel F ζ hζ q S P b)
  let z := S.borel.coordinate (retractL F ζ hζ q S P b)
  have pb : S.borel.projection b.val = Matrix.ProjGenLinGroup.mk
      (KubotaRankTwo.d (LocalField F q) z 1 * KubotaRankTwo.n (LocalField F q) t.toAdd) := by
    have he : (inBorel F ζ hζ q S P b).val =
        (S.borel.torus (S.borel.retract (inBorel F ζ hζ q S P b)) : ActualCover F ζ hζ q) *
          (S.borel.upperRoot t : ActualCover F ζ hζ q) := congrArg Subtype.val ht
    change S.borel.projection ((inBorel F ζ hζ q S P b).val) = _
    rw [he, map_mul, S.borel.torus_projection, S.borel.upperRoot_projection, map_mul]
    rfl
  have pa : S.borel.projection (eta F ζ hζ q π (0 : Fin 3)) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d (LocalField F q) (π ^ (0 : Fin 3).val) 1) :=
    (S.openCell P).projection_eq _
  have pw : S.borel.projection (KPPGLLocalCover.W F ζ hζ (Sum.inr q)) =
      Matrix.ProjGenLinGroup.mk (KPStandardLocalRootLifts.weylSwap (LocalField F q)) :=
    (S.openCell P).projection_eq _
  have pn (v : LocalField F q) : S.borel.projection (KPPGLLocalCover.N F ζ hζ (Sum.inr q) v) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n (LocalField F q) v) :=
    (S.openCell P).projection_eq _
  have pk : S.borel.projection (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inr q) k.val)) = Matrix.ProjGenLinGroup.mk k.val :=
    (S.openCell P).projection_eq _
  have pkw : S.borel.projection (kernelW (LocalField F q) S.borel .minus) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w (LocalField F q)) := by
    rw [kernelW, (S.openCell P).weyl_eq, KPRankOneOpenCellKernel.signedWeyl,
      (S.openCell P).projection_eq, KPRankOneOpenCellKernel.signedWeyl_matrix]
  have hdiag : diagonalLift F ζ hζ q π (0, 0) = eta F ζ hζ q π (0 : Fin 3) := by
    simp [diagonalLift, eta, KPPGLLocalCover.A, KPStandardLocalRootLifts.A]
  rw [hdiag] at hg
  have hp := congrArg S.borel.projection hg
  simp only [map_mul, pb, pa, pw, pn, pk, pkw] at hp
  have hp' : Matrix.ProjGenLinGroup.mk
      (KubotaRankTwo.w (LocalField F q) * KubotaRankTwo.n (LocalField F q) u *
        KubotaRankTwo.d (LocalField F q) (π ^ (0 : Fin 3).val) 1 *
          KPStandardLocalRootLifts.weylSwap (LocalField F q) * KubotaRankTwo.n (LocalField F q) x) =
      Matrix.ProjGenLinGroup.mk
        (KubotaRankTwo.d (LocalField F q) z 1 * KubotaRankTwo.n (LocalField F q) t.toAdd *
          KubotaRankTwo.d (LocalField F q) (π ^ (0 : Fin 3).val) 1 *
          k.val * KPStandardLocalRootLifts.weylSwap (LocalField F q)) := by
    simpa only [map_mul, mul_assoc] using hp
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hp'
  have h10 := congrArg (fun g : GL (Fin 2) (LocalField F q) => g 1 0) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two, KubotaRankTwo.w, KubotaRankTwo.n,
    KubotaRankTwo.d, KPStandardLocalRootLifts.weylSwap,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal_apply] at h10
  have hd := congrArg Matrix.GeneralLinearGroup.det hc
  simp only [map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hd
  have detd (v : (LocalField F q)ˣ) : Matrix.GeneralLinearGroup.det
      (KubotaRankTwo.d (LocalField F q) v 1) = v := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have detn (v : LocalField F q) : Matrix.GeneralLinearGroup.det
      (KubotaRankTwo.n (LocalField F q) v) = 1 := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have detw : Matrix.GeneralLinearGroup.det (KubotaRankTwo.w (LocalField F q)) = 1 := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, KubotaRankTwo.w, Matrix.det_fin_two]
  have detswap : Matrix.GeneralLinearGroup.det
      (KPStandardLocalRootLifts.weylSwap (LocalField F q)) = -1 := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, KPStandardLocalRootLifts.weylSwap,
      Matrix.det_fin_two]
  simp only [detd, detn, detw, detswap, one_mul, mul_one] at hd
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h10
  have hd' : c ^ 2 = z * Matrix.GeneralLinearGroup.det k.val := by
    apply mul_left_cancel (a := π ^ (0 : Fin 3).val)
    simpa [mul_assoc, mul_comm, mul_left_comm] using hd
  obtain ⟨r, hr⟩ := (hm.2 k.val k.property).1 1
  have huc : u * c = r ^ 3 := Units.ext (h10.trans hr.symm)
  obtain ⟨d, hdv⟩ := (hm.2 k.val k.property).2
  change d ^ 3 = Matrix.GeneralLinearGroup.det k.val at hdv
  have he₁ := congrArg (KPCubicExpansion.valuationExponent (LocalField F q)) huc
  have he₂ := congrArg (KPCubicExpansion.valuationExponent (LocalField F q)) hd'
  rw [← hdv] at he₂
  simp only [KPCubicExpansion.valuationExponent_mul] at he₁ he₂
  rw [← zpow_natCast c 2, KPCubicExpansion.valuationExponent_zpow,
    ← zpow_natCast d 3, KPCubicExpansion.valuationExponent_zpow] at he₂
  rw [← zpow_natCast r 3, KPCubicExpansion.valuationExponent_zpow] at he₁
  obtain ⟨a, ha⟩ := tame_base_borel_exponent_dvd
    F ζ hζ q S P hP b
  change KPCubicExpansion.valuationExponent (LocalField F q) z = 3 * a at ha
  apply (Int.dvd_iff_emod_eq_zero).mpr
  omega

private theorem expanding_shell_pairwise
    (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F)) :
    Pairwise (fun i j => Disjoint (expandingReverseCubeShell F q i)
      (expandingReverseCubeShell F q j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro u hi hj
  change _ = WithZero.exp (3 * (i : ℤ)) at hi
  change _ = WithZero.exp (3 * (j : ℤ)) at hj
  have he := WithZero.exp_injective (hi.symm.trans hj)
  exact hij (by omega)

private theorem actual_base_support_mem_expanding_union
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (π : (LocalField F q)ˣ) (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m)
    (u x : LocalField F q) (hx : x ∈ lowShell F q)
    (hg : kernelW (LocalField F q) S.borel .minus *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
      (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) ∈
      testSupport F ζ hζ q S P (diagonalLift F ζ hζ q π (0, 0)) m) :
    u ∈ ⋃ k : ℕ, expandingReverseCubeShell F q k := by
  obtain ⟨hu, hinv⟩ := actual_support_inverse_mem_lowShell F ζ hζ q S P π m hm u x hx hg
  let v : (LocalField F q)ˣ := Units.mk0 u hu
  have hd := actual_base_support_exponent_dvd F ζ hζ q S P hP π m hm v x hg
  obtain ⟨j, hj⟩ := hd
  have hv : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) u) ≠ 0 := by simpa using hu
  have hlog : WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt
      (LocalField F q) (valuation (LocalField F q) u)) = -3 * j := by
    change -WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt
      (LocalField F q) (valuation (LocalField F q) u)) = 3 * j at hj
    omega
  have hn : j ≤ 0 := by
    have hi : valuation (LocalField F q) u⁻¹ ≤ 1 := hinv
    have he := (map_le_map_iff
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q))).mpr hi
    rw [map_one, Valuation.map_inv, map_inv₀, ← WithZero.exp_log hv,
      ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_le_exp, hlog] at he
    omega
  apply Set.mem_iUnion.mpr
  refine ⟨(-j).toNat, ?_⟩
  change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) u) = WithZero.exp (3 * (((-j).toNat : ℕ) : ℤ))
  rw [← WithZero.exp_log hv, hlog, Int.toNat_of_nonneg (by omega)]
  congr 1
  ring

private theorem expanding_shell_measurable
    (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) (k : ℕ) :
    MeasurableSet (expandingReverseCubeShell F q k) := by
  let a : LocalField F q := ((π : LocalField F q)⁻¹) ^ (3 * k)
  have ha : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) a) = WithZero.exp (3 * (k : ℤ)) := by
    simp only [a, map_pow, map_inv₀, hπ, ← WithZero.exp_neg,
      ← WithZero.exp_nsmul]
    congr 1
    push_cast
    ring
  have he : expandingReverseCubeShell F q k =
      {u | valuation (LocalField F q) u = valuation (LocalField F q) a} := by
    ext u
    change _ = _ ↔ _ = _
    rw [← ha]
    exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).injective.eq_iff
  rw [he]
  apply IsClosed.measurableSet
  simpa only [← (valuation (LocalField F q)).restrict_inj] using
    (valuation (LocalField F q)).isClosed_sphere ((valuation (LocalField F q)).restrict a)

private theorem baseChart_decomposition_of_integrable
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m) (s : ℂ)
    (H : LocalField F q → LocalField F q → ℂ)
    (hH : ∀ x u, H x u = chartDeformedScalar F ζ hζ q S P hP
      (diagonalLift F ζ hζ q π (0, 0)) m s
      (kernelW (LocalField F q) S.borel .minus *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
        (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)))
    (hint : Integrable (Function.uncurry H) ((μ.restrict (lowShell F q)).prod μ)) :
    baseChartChamberIntegral F ζ hζ q S P hP μ π m s =
      ∑' k : ℕ, ∫ u in expandingReverseCubeShell F q k,
        ∫ x in lowShell F q, H x u ∂μ ∂μ := by
  have hs : ∀ u ∉ ⋃ k : ℕ, expandingReverseCubeShell F q k,
      ∫ x in lowShell F q, H x u ∂μ = 0 := by
    intro u hu
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [hH]
    apply dif_neg
    intro hg
    exact hu (actual_base_support_mem_expanding_union F ζ hζ q S P hP π m hm u x hx hg)
  have hi := hint.integral_prod_right
  have hswap := integral_integral_swap hint
  have hmeas := expanding_shell_measurable F q π hπ
  have hU : MeasurableSet (⋃ k : ℕ, expandingReverseCubeShell F q k) :=
    MeasurableSet.iUnion hmeas
  change (∫ x in lowShell F q, ∫ u, _ ∂μ ∂μ) = _
  simp_rw [← hH]
  rw [hswap]
  have hid : (⋃ k : ℕ, expandingReverseCubeShell F q k).indicator
      (fun u => ∫ x in lowShell F q, H x u ∂μ) =
      (fun u => ∫ x in lowShell F q, H x u ∂μ) := by
    funext u
    by_cases hu : u ∈ ⋃ k : ℕ, expandingReverseCubeShell F q k
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, hs u hu]
  have hset : (∫ u in ⋃ k : ℕ, expandingReverseCubeShell F q k,
      ∫ x in lowShell F q, H x u ∂μ ∂μ) =
      ∫ u, ∫ x in lowShell F q, H x u ∂μ ∂μ := by
    rw [← integral_indicator hU, hid]
  rw [← hset]
  exact integral_iUnion hmeas (expanding_shell_pairwise F q) hi.integrableOn

theorem eventual_baseChart_cube_shell_decomposition
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ s : ℂ, convergenceHalfPlane .minus s →
      baseChartChamberIntegral F ζ hζ q S P hP μ π m s =
        ∑' k : ℕ, ∫ u in expandingReverseCubeShell F q k,
          ∫ x in lowShell F q,
            chartDeformedScalar F ζ hζ q S P hP
          (diagonalLift F ζ hζ q π (0, 0)) m s
          (kernelW (LocalField F q) S.borel .minus *
            KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
            (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
              KPPGLLocalCover.N F ζ hζ (Sum.inr q) x)) ∂μ ∂μ := by
  obtain ⟨D, hD⟩ :=
    KPTameJacquetBruhatTests.TestConstruction.eventually_matrixChartDepth F q
  obtain ⟨J, hJ⟩ := ActualJoint.eventual_baseChart_joint_integrable
    F ζ hζ q S P hP μ htame π hπ
  refine ⟨max D J, fun m hm s hs => ?_⟩
  exact baseChart_decomposition_of_integrable F ζ hζ q S P hP μ π hπ m
    (hD m ((le_max_left D J).trans hm)) s _ (fun _ _ => rfl)
    (hJ m ((le_max_right D J).trans hm) s hs)

end DedekindZetaZeroFree.KPTameTransposeBaseChart.AugmentationSteps.CubeShell

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.PrincipalCubicLagrangianPreimage
section






open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def coveredTorusDiagonalRatioCubicProjection : E F ζ hζ →* KPGlobalCubicIdelePairing.D F :=
  (QuotientGroup.mk' (CubicCharacters.cubes (Ideles F))).comp
    (KPGlobalTorusFunctionData.p F ζ hζ)

private lemma diag_inverse (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F)
    (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) :
    (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit⁻¹.val = A⁻¹ 0 0 := by
  have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F) => B 0 0) A.inv_mul
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply, h10, mul_zero, add_zero, if_pos rfl] at h
  have hu := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit_spec
  change A⁻¹ 0 0 * A 0 0 = 1 at h
  let u := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit
  have hu' : (u : KPAdelicCoverRestrictedProduct.Adeles F) = A 0 0 := hu
  calc
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * 1 := (mul_one _).symm
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * (A⁻¹ 0 0 * A 0 0) := by rw [h]
    _ = A⁻¹ 0 0 := by rw [← hu']; simp [← mul_assoc, mul_comm]

private lemma diag_inverse11 (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F)
    (h10 : A 1 0 = 0) (h01 : A 0 1 = 0) :
    (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit⁻¹.val = A⁻¹ 1 1 := by
  have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F) => B 1 1) A.inv_mul
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply, h01, mul_zero, zero_add, if_pos rfl] at h
  have hu := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit_spec
  change A⁻¹ 1 1 * A 1 1 = 1 at h
  let u := (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit
  have hu' : (u : KPAdelicCoverRestrictedProduct.Adeles F) = A 1 1 := hu
  calc
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * 1 := (mul_one _).symm
    _ = (u⁻¹ : KPGlobalTorusFunctionData.Ideles F).val * (A⁻¹ 1 1 * A 1 1) := by rw [h]
    _ = A⁻¹ 1 1 := by rw [← hu']; simp [← mul_assoc, mul_comm]

private lemma preimage_diag (A : KPGlobalTorusFunctionData.AdelicMatrixGroup F)
    (hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A ∈
      KPGlobalTorusFunctionData.ordinaryTorus F) : A 1 0 = 0 ∧ A 0 1 = 0 := by
  obtain ⟨B, hB, h10, h01⟩ := hA
  rw [QuotientGroup.mk'_eq_mk'] at hB
  obtain ⟨z, hz, he⟩ := hB
  obtain ⟨u, rfl⟩ := hz
  rw [← he]
  simp [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.mul_apply, Matrix.scalar, Fin.sum_univ_two, h01, h10]

private lemma ratio_continuous : Continuous (KPGlobalTorusFunctionData.torusRatio F) := by
  let q := QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
  let S := (KPGlobalTorusFunctionData.ordinaryTorus F : Set (KPAdelicCoverRestrictedProduct.AdelicPGL2 F))
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  apply (hq.restrictPreimage S).isQuotientMap.continuous_iff.mpr
  let u (A : q ⁻¹' S) := (KPGlobalTorusFunctionData.diagonal_entries_units F A.val
    (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2).1.unit
  let w (A : q ⁻¹' S) := (KPGlobalTorusFunctionData.diagonal_entries_units F A.val
    (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2).2.unit
  have hu : Continuous u := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun A : q ⁻¹' S => (u A).val)
      have he : (fun A : q ⁻¹' S => (u A).val) = fun A => A.val 0 0 := by
        funext A; exact IsUnit.unit_spec _
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A 0 0) from (continuous_apply 0).comp ((continuous_apply 0).comp (Units.continuous_val : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A.val)))).comp continuous_subtype_val
    · have he : (fun A : q ⁻¹' S => (u A)⁻¹.val) = fun A => A.val⁻¹ 0 0 := by
        funext A; exact diag_inverse F A.val (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2
      change Continuous (fun A : q ⁻¹' S => (u A)⁻¹.val)
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A⁻¹ 0 0) from (continuous_apply 0).comp ((continuous_apply 0).comp (Units.continuous_coe_inv : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => (A⁻¹ : KPGlobalTorusFunctionData.AdelicMatrixGroup F).val)))).comp continuous_subtype_val
  have hw : Continuous w := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun A : q ⁻¹' S => (w A).val)
      have he : (fun A : q ⁻¹' S => (w A).val) = fun A => A.val 1 1 := by
        funext A; exact IsUnit.unit_spec _
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A 1 1) from (continuous_apply 1).comp ((continuous_apply 1).comp (Units.continuous_val : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A.val)))).comp continuous_subtype_val
    · have he : (fun A : q ⁻¹' S => (w A)⁻¹.val) = fun A => A.val⁻¹ 1 1 := by
        funext A; exact diag_inverse11 F A.val (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2
      change Continuous (fun A : q ⁻¹' S => (w A)⁻¹.val)
      rw [he]
      exact (show Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => A⁻¹ 1 1) from (continuous_apply 1).comp ((continuous_apply 1).comp (Units.continuous_coe_inv : Continuous (fun A : KPGlobalTorusFunctionData.AdelicMatrixGroup F => (A⁻¹ : KPGlobalTorusFunctionData.AdelicMatrixGroup F).val)))).comp continuous_subtype_val
  have he : (KPGlobalTorusFunctionData.torusRatio F) ∘ S.restrictPreimage q =
      fun A => u A * (w A)⁻¹ := by
    funext A
    apply Units.ext
    exact KPGlobalTorusFunctionData.ratio_formula F _ A.val rfl
      (preimage_diag F A.val A.property).1 (preimage_diag F A.val A.property).2
  rw [he]
  exact hu.mul hw.inv

private theorem p_continuous : Continuous (KPGlobalTorusFunctionData.p F ζ hζ) := by
  apply (ratio_continuous F).comp
  exact ((KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous.comp
    continuous_subtype_val).subtype_mk (fun t => t.property)

private theorem pD_continuous : Continuous (coveredTorusDiagonalRatioCubicProjection F ζ hζ) :=
  (QuotientGroup.isOpenQuotientMap_mk).continuous.comp (p_continuous F ζ hζ)

private theorem p_rational (a : Fˣ) :
    KPGlobalTorusFunctionData.p F ζ hζ (KPGlobalTorusFunctionData.s F ζ hζ a) =
      IdeleGroup.unitEmbedding (𝓞 F) F a := by
  let A := KPAdelicCoverRestrictedProduct.rationalBase F (KubotaRankTwo.d F a 1)
  have hp : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ
      (KPGlobalTorusFunctionData.s F ζ hζ a).val =
      QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A := by
    change QuotientGroup.mk' _ (KPAdelicCoverRestrictedProduct.projection F ζ hζ
      (KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ _)) = _
    rw [KPAdelicCoverRestrictedProduct.projection_rationalSection]
    rfl
  have h10 : A 1 0 = 0 := by simp [A, KPAdelicCoverRestrictedProduct.rationalBase]
  have h01 : A 0 1 = 0 := by simp [A, KPAdelicCoverRestrictedProduct.rationalBase]
  have h := KPGlobalTorusFunctionData.ratio_formula F
    ⟨_, (KPGlobalTorusFunctionData.s F ζ hζ a).property⟩ A hp.symm h10 h01
  apply Units.ext
  change (KPGlobalTorusFunctionData.torusRatio F
    ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ (KPGlobalTorusFunctionData.s F ζ hζ a).val,
      (KPGlobalTorusFunctionData.s F ζ hζ a).property⟩ : KPGlobalTorusFunctionData.Adeles F) = _
  rw [h]
  have he1 : (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit =
      IdeleGroup.unitEmbedding (𝓞 F) F a := by
    apply Units.ext
    rw [IsUnit.unit_spec]
    simp [A, KPAdelicCoverRestrictedProduct.rationalBase, NumberField.IdeleGroup.unitEmbedding]
  have he2 : (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit = 1 := by
    apply Units.ext
    rw [IsUnit.unit_spec]
    simp [A, KPAdelicCoverRestrictedProduct.rationalBase]
  simp [he1, he2]

private theorem pD_rational (a : Fˣ) :
    coveredTorusDiagonalRatioCubicProjection F ζ hζ (KPGlobalTorusFunctionData.s F ζ hζ a) =
      KPGlobalPrincipalCubicLagrangian.principalClass F a := by
  rw [coveredTorusDiagonalRatioCubicProjection, MonoidHom.comp_apply, p_rational F ζ hζ a]
  rfl

 theorem principalCubicLagrangianPreimage_diagonalPGL_torusRatio (t : KPGlobalTorusFunctionData.ordinaryTorus F) :
    KPGlobalCubicIdelePairing.diagonalPGL F (KPGlobalTorusFunctionData.torusRatio F t) = t.val := by
  let A := Classical.choose t.property
  have hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A = t.val ∧
      A 1 0 = 0 ∧ A 0 1 = 0 := Classical.choose_spec t.property
  let u := (KPGlobalTorusFunctionData.diagonal_entries_units F A hA.2.1 hA.2.2).1.unit
  let w := (KPGlobalTorusFunctionData.diagonal_entries_units F A hA.2.1 hA.2.2).2.unit
  have hu : (u : KPAdelicCoverRestrictedProduct.Adeles F) = A 0 0 := IsUnit.unit_spec _
  have hw : (w : KPAdelicCoverRestrictedProduct.Adeles F) = A 1 1 := IsUnit.unit_spec _
  have heq : A = KPGlobalCubicIdelePairing.diagonalHom F (u * w⁻¹) *
      Matrix.GeneralLinearGroup.scalar (Fin 2) w := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar, hu, hA.2.1, hA.2.2]
    exact hw.symm
  change QuotientGroup.mk' _ (KPGlobalCubicIdelePairing.diagonalHom F (u * w⁻¹)) = t.val
  rw [← hA.1, heq]
  have hs : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
      (Matrix.GeneralLinearGroup.scalar (Fin 2) w) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨w, rfl⟩
  rw [(QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).map_mul, hs, mul_one]

 def coveredTorusDiagonalRatioPullbackHom : E F ζ hζ →* KPGlobalCubicIdelePairing.E F ζ hζ where
  toFun e := ⟨(e.val, KPGlobalTorusFunctionData.p F ζ hζ e),
    (principalCubicLagrangianPreimage_diagonalPGL_torusRatio F ⟨_, e.property⟩).symm⟩
  map_one' := by apply Subtype.ext; exact Prod.ext rfl (map_one _)
  map_mul' x y := by apply Subtype.ext; exact Prod.ext rfl (map_mul _ _ _)

private theorem torusPullbackBridge_injective :
    Function.Injective (coveredTorusDiagonalRatioPullbackHom F ζ hζ) := by
  intro x y h
  exact Subtype.ext (congrArg (fun t : KPGlobalCubicIdelePairing.E F ζ hζ => t.val.1) h)

private theorem torusPullbackBridge_surjective :
    Function.Surjective (coveredTorusDiagonalRatioPullbackHom F ζ hζ) := by
  intro t
  have ht : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ t.val.1 =
      KPGlobalCubicIdelePairing.diagonalPGL F t.val.2 :=
    t.property
  have hmem : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ t.val.1 ∈
      KPGlobalTorusFunctionData.ordinaryTorus F := by
    rw [ht]
    exact ⟨KPGlobalCubicIdelePairing.diagonalHom F t.val.2, rfl,
      by simp [KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix],
      by simp [KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix]⟩
  refine ⟨⟨t.val.1, hmem⟩, ?_⟩
  apply Subtype.ext
  refine Prod.ext rfl ?_
  show KPGlobalTorusFunctionData.p F ζ hζ ⟨t.val.1, hmem⟩ = t.val.2
  let A := KPGlobalCubicIdelePairing.diagonalHom F t.val.2
  have hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A =
      (⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ t.val.1, hmem⟩ :
        KPGlobalTorusFunctionData.ordinaryTorus F).val := by
    change QuotientGroup.mk' _ (KPGlobalCubicIdelePairing.diagonalHom F t.val.2) =
      KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ t.val.1
    rw [ht]
    rfl
  have h10 : A 1 0 = 0 := by
    simp [A, KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix]
  have h01 : A 0 1 = 0 := by
    simp [A, KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix]
  have h := KPGlobalTorusFunctionData.ratio_formula F
    ⟨_, hmem⟩ A hA h10 h01
  apply Units.ext
  change (KPGlobalTorusFunctionData.torusRatio F
    ⟨KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ t.val.1, hmem⟩ :
      KPGlobalTorusFunctionData.Adeles F) = _
  rw [h]
  have he1 : (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).1.unit = t.val.2 := by
    apply Units.ext
    rw [IsUnit.unit_spec]
    simp [A, KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix]
  have he2 : (KPGlobalTorusFunctionData.diagonal_entries_units F A h10 h01).2.unit = 1 := by
    apply Units.ext
    rw [IsUnit.unit_spec]
    simp [A, KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix]
  simp [he1, he2]

private theorem commute_iff_beta (x y : E F ζ hζ) :
    Commute x y ↔ KPGlobalCubicIdelePairing.beta3 F ζ hζ
      (coveredTorusDiagonalRatioCubicProjection F ζ hζ x) (coveredTorusDiagonalRatioCubicProjection F ζ hζ y) = 1 := by
  have h := KPGlobalCubicIdelePairing.commutator_annihilators F ζ hζ
    (coveredTorusDiagonalRatioPullbackHom F ζ hζ x) (coveredTorusDiagonalRatioPullbackHom F ζ hζ y)
  constructor
  · intro hc
    exact h.mp (hc.map (coveredTorusDiagonalRatioPullbackHom F ζ hζ))
  · intro hb
    apply torusPullbackBridge_injective F ζ hζ
    simpa only [map_mul] using (h.mpr hb).eq

private theorem center_eq_pD_ker : Z F ζ hζ = (coveredTorusDiagonalRatioCubicProjection F ζ hζ).ker := by
  have hcenter : (Z F ζ hζ : Subgroup (E F ζ hζ)) =
      (KPGlobalCubicIdelePairing.Z F ζ hζ).comap (coveredTorusDiagonalRatioPullbackHom F ζ hζ) := by
    apply le_antisymm
    · intro z hz
      rw [Subgroup.mem_comap, Subgroup.mem_center_iff]
      intro w
      obtain ⟨u, rfl⟩ := torusPullbackBridge_surjective F ζ hζ w
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz u]
    · intro z hz
      rw [Subgroup.mem_center_iff]
      intro w
      apply torusPullbackBridge_injective F ζ hζ
      rw [map_mul, map_mul,
        Subgroup.mem_center_iff.mp (Subgroup.mem_comap.mp hz) (coveredTorusDiagonalRatioPullbackHom F ζ hζ w)]
  rw [hcenter, KPGlobalCubicIdelePairing.torus_center F ζ hζ, coveredTorusDiagonalRatioCubicProjection,
    ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  rfl

private theorem mem_A_iff_annihilator (x : KPGlobalCubicIdelePairing.D F) :
    x ∈ KPGlobalPrincipalCubicLagrangian.A F ↔
      x ∈ KPGlobalPrincipalCubicLagrangian.annihilator F ζ hζ
        (KPGlobalPrincipalCubicLagrangian.A F) := by
  rw [KPGlobalPrincipalCubicLagrangian.principal_self_annihilating F ζ hζ]
  simp

theorem rational_subgroup_geometry :
    rationalCenterSubgroup F ζ hζ =
      (KPGlobalPrincipalCubicLagrangian.A F).comap
        ((QuotientGroup.mk' (CubicCharacters.cubes (Ideles F))).comp
          (KPGlobalTorusFunctionData.p F ζ hζ)) ∧
    IsClosed (rationalCenterSubgroup F ζ hζ : Set (E F ζ hζ)) ∧
    KPLocalPolarization.IsMaximalAbelian (rationalCenterSubgroup F ζ hζ) := by
  have hiso : ∀ a ∈ KPGlobalPrincipalCubicLagrangian.A F,
      ∀ b ∈ KPGlobalPrincipalCubicLagrangian.A F,
      KPGlobalCubicIdelePairing.beta3 F ζ hζ a b = 1 := by
    intro a ha b hb
    exact (mem_A_iff_annihilator F ζ hζ a).mp ha b hb
  have hR : rationalCenterSubgroup F ζ hζ =
      (KPGlobalPrincipalCubicLagrangian.A F).comap (coveredTorusDiagonalRatioCubicProjection F ζ hζ) := by
    ext x
    constructor
    · intro hx
      rw [Subgroup.mem_comap]
      have hx' : x ∈ (KPGlobalTorusFunctionData.s F ζ hζ).range ⊔ Z F ζ hζ := hx
      obtain ⟨u, hu, z, hz, hxz⟩ := Subgroup.mem_sup_of_normal_right.mp hx'
      obtain ⟨a, rfl⟩ := hu
      have hz1 : coveredTorusDiagonalRatioCubicProjection F ζ hζ z = 1 := by
        have hmem : z ∈ (coveredTorusDiagonalRatioCubicProjection F ζ hζ).ker := by
          rw [← center_eq_pD_ker F ζ hζ]; exact hz
        exact MonoidHom.mem_ker.mp hmem
      rw [← hxz, map_mul, pD_rational F ζ hζ a, hz1, mul_one]
      exact ⟨a, rfl⟩
    · intro hx
      obtain ⟨a, ha⟩ := hx
      have h1 : coveredTorusDiagonalRatioCubicProjection F ζ hζ ((KPGlobalTorusFunctionData.s F ζ hζ a)⁻¹ * x) = 1 := by
        rw [map_mul, map_inv, pD_rational F ζ hζ a, ha.symm, inv_mul_cancel]
      have hz : (KPGlobalTorusFunctionData.s F ζ hζ a)⁻¹ * x ∈ Z F ζ hζ := by
        rw [center_eq_pD_ker F ζ hζ]
        exact MonoidHom.mem_ker.mpr h1
      have hx' : x = KPGlobalTorusFunctionData.s F ζ hζ a *
          ((KPGlobalTorusFunctionData.s F ζ hζ a)⁻¹ * x) := by group
      rw [hx']
      exact Subgroup.mul_mem _
        (Subgroup.mem_sup_left (⟨a, rfl⟩ : KPGlobalTorusFunctionData.s F ζ hζ a ∈
          (KPGlobalTorusFunctionData.s F ζ hζ).range))
        (Subgroup.mem_sup_right hz)
  refine ⟨hR, ?_, ?_⟩
  · rw [hR]
    haveI : T2Space (KPGlobalCubicIdelePairing.D F) := KPGlobalCubicIdelePairing.hausdorff F
    haveI : DiscreteTopology (KPGlobalPrincipalCubicLagrangian.A F) :=
      KPGlobalPrincipalCubicLagrangian.principal_discrete F ζ hζ
    have hAcl : IsClosed
        (KPGlobalPrincipalCubicLagrangian.A F : Set (KPGlobalCubicIdelePairing.D F)) :=
      Subgroup.isClosed_of_discreteTopology
    show IsClosed (coveredTorusDiagonalRatioCubicProjection F ζ hζ ⁻¹'
      (KPGlobalPrincipalCubicLagrangian.A F : Set (KPGlobalCubicIdelePairing.D F)))
    exact hAcl.preimage (pD_continuous F ζ hζ)
  · rw [hR]
    refine ⟨?_, ?_⟩
    · intro x hx y hy
      exact (commute_iff_beta F ζ hζ x y).mpr
        (hiso (coveredTorusDiagonalRatioCubicProjection F ζ hζ x) hx (coveredTorusDiagonalRatioCubicProjection F ζ hζ y) hy)
    · intro B hB hBab
      apply le_antisymm _ hB
      intro x hx
      show coveredTorusDiagonalRatioCubicProjection F ζ hζ x ∈ KPGlobalPrincipalCubicLagrangian.A F
      rw [mem_A_iff_annihilator F ζ hζ]
      intro y hy
      obtain ⟨a₀, rfl⟩ := hy
      have hs_mem : KPGlobalTorusFunctionData.s F ζ hζ a₀ ∈
          (KPGlobalPrincipalCubicLagrangian.A F).comap (coveredTorusDiagonalRatioCubicProjection F ζ hζ) := by
        rw [Subgroup.mem_comap, pD_rational F ζ hζ a₀]
        exact ⟨a₀, rfl⟩
      have hcomm : Commute x (KPGlobalTorusFunctionData.s F ζ hζ a₀) :=
        hBab x hx _ (hB hs_mem)
      have hbeta := (commute_iff_beta F ζ hζ x (KPGlobalTorusFunctionData.s F ζ hζ a₀)).mp hcomm
      rwa [pD_rational F ζ hζ a₀] at hbeta

end
end DedekindZetaZeroFree.KPGlobalCenterRationalCharacterExtension

end
