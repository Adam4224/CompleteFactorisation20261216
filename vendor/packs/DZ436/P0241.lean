-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Group.Neighborhood
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Data.Complex.Basic

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.AlternatingSymbolDefect
section







namespace DedekindZetaZeroFree

namespace KubotaDefectSymbolAlgebra

theorem one_left
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (a : Kˣ) : B 1 a = 1 := by
  have h := hL 1 1 a
  rw [one_mul] at h
  have h2 : B 1 a * 1 = B 1 a * B 1 a := by rw [mul_one]; exact h
  exact (mul_left_cancel h2).symm

theorem one_right
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (a : Kˣ) : B a 1 = 1 := by
  have h := hR a 1 1
  rw [mul_one] at h
  have h2 : B a 1 * 1 = B a 1 * B a 1 := by rw [mul_one]; exact h
  exact (mul_left_cancel h2).symm

theorem inv_left
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (a b : Kˣ) : B a⁻¹ b = (B a b)⁻¹ := by
  have h1 : B 1 b = 1 := one_left K M B hL b
  have h := hL a a⁻¹ b
  rw [mul_inv_cancel, h1] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem inv_right
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (a b : Kˣ) : B a b⁻¹ = (B a b)⁻¹ := by
  have h1 : B a 1 = 1 := one_right K M B hR a
  have h := hR a b b⁻¹
  rw [mul_inv_cancel, h1] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem inv_inv
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (a b : Kˣ) : B a⁻¹ b⁻¹ = B a b := by
  have h1 : B a⁻¹ b⁻¹ = (B a b⁻¹)⁻¹ := inv_left K M B hL a b⁻¹
  have h2 : B a b⁻¹ = (B a b)⁻¹ := inv_right K M B hR a b
  rw [h1, h2]
  simp

theorem div_left
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (a b c : Kˣ) : B (a / b) c = B a c / B b c := by
  rw [div_eq_mul_inv, hL a b⁻¹ c, inv_left K M B hL b c, div_eq_mul_inv]

theorem div_right
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (a b c : Kˣ) : B a (b / c) = B a b / B a c := by
  rw [div_eq_mul_inv, hR a b c⁻¹, inv_right K M B hR a c, div_eq_mul_inv]

theorem skew_symmetry
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (hAlt : ∀ a : Kˣ, B a a = 1)
    (a b : Kˣ) : B a b = (B b a)⁻¹ := by
  have h := hL a b (a * b)
  rw [hAlt (a * b), hR a a b, hR b a b, hAlt a, hAlt b] at h
  simp only [one_mul, mul_one] at h
  exact (eq_inv_of_mul_eq_one_left h.symm)

theorem neg_one_right
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (hCub : ∀ a b : Kˣ, (B a b) ^ 3 = 1)
    (a : Kˣ) : B a (-1) = 1 := by
  have h2 : (B a (-1)) ^ 2 = 1 := by
    rw [pow_two, ← hR a (-1) (-1), show (-1 : Kˣ) * (-1) = 1 by simp]
    exact one_right K M B hR a
  have h3 : (B a (-1)) ^ 3 = 1 := hCub a (-1)
  rw [show (3:ℕ) = 2 + 1 from rfl, pow_succ] at h3
  rw [h2, one_mul] at h3
  exact h3

theorem neg_one_left
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (hCub : ∀ a b : Kˣ, (B a b) ^ 3 = 1)
    (a : Kˣ) : B (-1) a = 1 := by
  have h2 : (B (-1) a) ^ 2 = 1 := by
    rw [pow_two, ← hL (-1) (-1) a, show (-1 : Kˣ) * (-1) = 1 by simp]
    exact one_left K M B hL a
  have h3 : (B (-1) a) ^ 3 = 1 := hCub (-1) a
  rw [show (3:ℕ) = 2 + 1 from rfl, pow_succ] at h3
  rw [h2, one_mul] at h3
  exact h3

theorem neg_self
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (hAlt : ∀ a : Kˣ, B a a = 1)
    (hCub : ∀ a b : Kˣ, (B a b) ^ 3 = 1)
    (a : Kˣ) : B a (-a) = 1 := by
  rw [show -a = a * (-1) by simp, hR a a (-1), hAlt a,
    neg_one_right K M B hR hCub a, one_mul]

end KubotaDefectSymbolAlgebra

theorem kp_kubota_defect_symbol_algebra
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (hAlt : ∀ a : Kˣ, B a a = 1)
    (r x y z t v p q : Kˣ) :
    B (z / r) (z / (x * p)) * B (t / z) (t / (v * p * q)) /
        (B (y / x) (y / (v * q)) * B (t / r) (t / (y * p))) =
      B (t * x / (z * y)) (z * y / (r * v * q)) := by
  have s_rx : B x r = (B r x)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt x r
  have s_ry : B y r = (B r y)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt y r
  have s_rz : B z r = (B r z)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt z r
  have s_rt : B t r = (B r t)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt t r
  have s_rv : B v r = (B r v)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt v r
  have s_rp : B p r = (B r p)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt p r
  have s_rq : B q r = (B r q)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt q r
  have s_xy : B y x = (B x y)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt y x
  have s_xz : B z x = (B x z)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt z x
  have s_xt : B t x = (B x t)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt t x
  have s_xv : B v x = (B x v)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt v x
  have s_xp : B p x = (B x p)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt p x
  have s_xq : B q x = (B x q)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt q x
  have s_yz : B z y = (B y z)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt z y
  have s_yt : B t y = (B y t)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt t y
  have s_yv : B v y = (B y v)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt v y
  have s_yp : B p y = (B y p)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt p y
  have s_yq : B q y = (B y q)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt q y
  have s_zt : B t z = (B z t)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt t z
  have s_zv : B v z = (B z v)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt v z
  have s_zp : B p z = (B z p)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt p z
  have s_zq : B q z = (B z q)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt q z
  have s_tv : B v t = (B t v)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt v t
  have s_tp : B p t = (B t p)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt p t
  have s_tq : B q t = (B t q)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt q t
  have s_vp : B p v = (B v p)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt p v
  have s_vq : B q v = (B v q)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt q v
  have s_pq : B q p = (B p q)⁻¹ := KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt q p
  simp only [
    div_eq_mul_inv, hL, hR,
    KubotaDefectSymbolAlgebra.one_left K M B hL, KubotaDefectSymbolAlgebra.one_right K M B hR,
    KubotaDefectSymbolAlgebra.inv_left K M B hL, KubotaDefectSymbolAlgebra.inv_right K M B hR, hAlt,
    s_rx, s_ry, s_rz, s_rt, s_rv, s_rp, s_rq, s_xy, s_xz, s_xt, s_xv, s_xp, s_xq, s_yz, s_yt, s_yv, s_yp, s_yq, s_zt, s_zv, s_zp, s_zq, s_tv, s_tp, s_tq, s_vp, s_vq, s_pq]
  apply Additive.ofMul.injective
  have omul : ∀ p q : M, Additive.ofMul (p * q) = Additive.ofMul p + Additive.ofMul q :=
    fun p q => rfl
  have oinv : ∀ p : M, Additive.ofMul p⁻¹ = - Additive.ofMul p := fun p => rfl
  have oone : Additive.ofMul (1 : M) = 0 := rfl
  simp only [div_eq_mul_inv, omul, oinv, oone, one_mul, mul_one, inv_one]
  abel

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.GL2BruhatCoordinates
section






namespace DedekindZetaZeroFree
namespace KubotaRankTwo

universe u

abbrev GL2 (K : Type u) [Field K] := Matrix.GeneralLinearGroup (Fin 2) K

abbrev det (K : Type u) [Field K] : GL2 K →* Kˣ :=
  Matrix.GeneralLinearGroup.det

noncomputable def x (K : Type u) [Field K] (g : GL2 K) : K := by
  classical
  exact if (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 then
    (g : Matrix (Fin 2) (Fin 2) K) 1 1 else
    (g : Matrix (Fin 2) (Fin 2) K) 1 0

theorem x_ne_zero (K : Type u) [Field K] (g : GL2 K) : x K g ≠ 0 := by
  classical
  unfold x
  split_ifs with hc
  · intro hd
    have hdet := Matrix.GeneralLinearGroup.det_ne_zero g
    simp only [Matrix.det_fin_two, hc, hd, mul_zero, zero_mul, sub_self] at hdet
    exact hdet rfl
  · exact hc

noncomputable def X (K : Type u) [Field K] (g : GL2 K) : Kˣ :=
  Units.mk0 (x K g) (x_ne_zero K g)

private theorem x_congr (K : Type u) [Field K] {g h : GL2 K}
    (h10 : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = (h : Matrix (Fin 2) (Fin 2) K) 1 0)
    (h11 : (g : Matrix (Fin 2) (Fin 2) K) 1 1 = (h : Matrix (Fin 2) (Fin 2) K) 1 1) :
    x K g = x K h := by
  unfold x
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · rw [if_pos hc, if_pos (h10 ▸ hc)]
    exact h11
  · rw [if_neg hc, if_neg (fun hh => hc (h10.symm ▸ hh))]
    exact h10

def n (K : Type u) [Field K] (t : K) : GL2 K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, t; 0, 1] (by
    simp [Matrix.det_fin_two])

def d (K : Type u) [Field K] (u v : Kˣ) : GL2 K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(u : K), 0; 0, (v : K)] (by
    simpa [Matrix.det_fin_two] using mul_ne_zero u.ne_zero v.ne_zero)

def w (K : Type u) [Field K] : GL2 K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0] (by
    simp [Matrix.det_fin_two])

@[simp] theorem coe_n (K : Type u) [Field K] (t : K) :
    (n K t : Matrix (Fin 2) (Fin 2) K) = !![1, t; 0, 1] := rfl

@[simp] theorem coe_d (K : Type u) [Field K] (u v : Kˣ) :
    (d K u v : Matrix (Fin 2) (Fin 2) K) = !![(u : K), 0; 0, (v : K)] := rfl

@[simp] theorem coe_w (K : Type u) [Field K] :
    (w K : Matrix (Fin 2) (Fin 2) K) = !![0, -1; 1, 0] := rfl

@[simp] theorem det_n (K : Type u) [Field K] (t : K) : det K (n K t) = 1 := by
  ext
  simp [Matrix.GeneralLinearGroup.val_det_apply, coe_n, Matrix.det_fin_two]

@[simp] theorem det_d (K : Type u) [Field K] (u v : Kˣ) :
    det K (d K u v) = u * v := by
  ext
  simp [Matrix.GeneralLinearGroup.val_det_apply, coe_d, Matrix.det_fin_two]

@[simp] theorem det_w (K : Type u) [Field K] : det K (w K) = 1 := by
  ext
  simp [Matrix.GeneralLinearGroup.val_det_apply, coe_w, Matrix.det_fin_two]

@[simp] theorem X_one (K : Type u) [Field K] : X K (1 : GL2 K) = 1 := by
  ext
  simp [X, x]

@[simp] theorem X_n (K : Type u) [Field K] (t : K) : X K (n K t) = 1 := by
  ext
  simp [X, x, coe_n]

@[simp] theorem X_d (K : Type u) [Field K] (u v : Kˣ) : X K (d K u v) = v := by
  ext
  simp [X, x, coe_d]

@[simp] theorem X_w (K : Type u) [Field K] : X K (w K) = 1 := by
  ext
  simp [X, x, coe_w]

@[simp] theorem X_n_mul (K : Type u) [Field K] (g : GL2 K) (t : K) :
    X K (n K t * g) = X K g := by
  apply Units.ext
  show x K (n K t * g) = x K g
  exact x_congr K (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])

@[simp] theorem X_mul_n (K : Type u) [Field K] (g : GL2 K) (t : K) :
    X K (g * n K t) = X K g := by
  apply Units.ext
  show x K (g * n K t) = x K g
  have h10 : ((g : Matrix (Fin 2) (Fin 2) K) * (n K t : Matrix (Fin 2) (Fin 2) K)) 1 0 =
      (g : Matrix (Fin 2) (Fin 2) K) 1 0 := by simp [Matrix.mul_apply]
  have h11 : ((g : Matrix (Fin 2) (Fin 2) K) * (n K t : Matrix (Fin 2) (Fin 2) K)) 1 1 =
      (g : Matrix (Fin 2) (Fin 2) K) 1 0 * t +
        (g : Matrix (Fin 2) (Fin 2) K) 1 1 := by simp [Matrix.mul_apply]
  unfold x
  simp only [Matrix.GeneralLinearGroup.coe_mul]
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · have hc' : ((g : Matrix (Fin 2) (Fin 2) K) *
        (n K t : Matrix (Fin 2) (Fin 2) K)) 1 0 = 0 := by rw [h10]; exact hc
    rw [if_pos hc', if_pos hc, h11, hc]
    ring
  · have hc' : ¬ (((g : Matrix (Fin 2) (Fin 2) K) *
        (n K t : Matrix (Fin 2) (Fin 2) K)) 1 0 = 0) := by rw [h10]; exact hc
    rw [if_neg hc', if_neg hc, h10]

theorem X_n_mul_mul_n (K : Type u) [Field K] (g h : GL2 K) (t t' : K) :
    X K (n K t * g * h * n K t') = X K (g * h) := by
  rw [show n K t * g * h * n K t' = n K t * (g * h) * n K t' from by group]
  rw [X_mul_n, X_n_mul]

theorem topLeft_ne_zero (K : Type u) [Field K] (g : GL2 K)
    (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) :
    (g : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := by
  intro ha
  have hdet := Matrix.GeneralLinearGroup.det_ne_zero g
  simp only [Matrix.det_fin_two, hc, ha, mul_zero, zero_mul, sub_self] at hdet
  exact hdet rfl

theorem bottomRight_ne_zero (K : Type u) [Field K] (g : GL2 K)
    (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) :
    (g : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 0 := by
  intro hd
  have hdet := Matrix.GeneralLinearGroup.det_ne_zero g
  simp only [Matrix.det_fin_two, hc, hd, mul_zero, zero_mul, sub_self] at hdet
  exact hdet rfl

theorem bruhat_closed (K : Type u) [Field K] (g : GL2 K)
    (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) :
    g = d K
      (Units.mk0 ((g : Matrix (Fin 2) (Fin 2) K) 0 0) (topLeft_ne_zero K g hc))
      (Units.mk0 ((g : Matrix (Fin 2) (Fin 2) K) 1 1) (bottomRight_ne_zero K g hc)) *
      n K (((g : Matrix (Fin 2) (Fin 2) K) 0 1) /
        ((g : Matrix (Fin 2) (Fin 2) K) 0 0)) := by
  have ha : (g : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := topLeft_ne_zero K g hc
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, coe_d, coe_n, hc] <;>
    field_simp <;> ring

theorem bruhat_open (K : Type u) [Field K] (g : GL2 K)
    (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    g = n K (((g : Matrix (Fin 2) (Fin 2) K) 0 0) /
        ((g : Matrix (Fin 2) (Fin 2) K) 1 0)) *
      d K (det K g / Units.mk0 ((g : Matrix (Fin 2) (Fin 2) K) 1 0) hc)
        (Units.mk0 ((g : Matrix (Fin 2) (Fin 2) K) 1 0) hc) *
      w K *
      n K (((g : Matrix (Fin 2) (Fin 2) K) 1 1) /
        ((g : Matrix (Fin 2) (Fin 2) K) 1 0)) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, coe_d, coe_n, coe_w, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_two, Units.val_div_eq_div_val] <;>
    field_simp <;> ring

end KubotaRankTwo
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.RootAndDiagonalDefects
section







namespace DedekindZetaZeroFree
namespace KubotaElementaryLastArgument

open KubotaRankTwo

noncomputable def tau
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M) (g h : KubotaRankTwo.GL2 K) : M :=
  B (KubotaRankTwo.X K (g * h) / KubotaRankTwo.X K g)
    (KubotaRankTwo.X K (g * h) /
      (KubotaRankTwo.X K h * KubotaRankTwo.det K g))

noncomputable def defect
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M) (g h k : KubotaRankTwo.GL2 K) : M :=
  tau K M B g h * tau K M B (g * h) k /
    (tau K M B h k * tau K M B g (h * k))

private lemma x_botLeft (K : Type*) [Field K] (g : GL2 K)
    (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    x K g = (g : Matrix (Fin 2) (Fin 2) K) 1 0 := by
  unfold x; rw [if_neg hc]

private lemma x_botRight (K : Type*) [Field K] (g : GL2 K)
    (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) :
    x K g = (g : Matrix (Fin 2) (Fin 2) K) 1 1 := by
  unfold x; rw [if_pos hc]

private lemma entry_botLeft (K : Type*) [Field K] (g : GL2 K) (u v : Kˣ) :
    ((g * d K u v : GL2 K) : Matrix (Fin 2) (Fin 2) K) 1 0 =
      (g : Matrix (Fin 2) (Fin 2) K) 1 0 * (u : K) := by
  simp [coe_d, Matrix.mul_apply, Fin.sum_univ_two]

private lemma entry_botRight (K : Type*) [Field K] (g : GL2 K) (u v : Kˣ) :
    ((g * d K u v : GL2 K) : Matrix (Fin 2) (Fin 2) K) 1 1 =
      (g : Matrix (Fin 2) (Fin 2) K) 1 1 * (v : K) := by
  simp [coe_d, Matrix.mul_apply, Fin.sum_univ_two]

private lemma entry10_mul (K : Type*) [Field K] (g h : GL2 K) :
    ((g * h : GL2 K) : Matrix (Fin 2) (Fin 2) K) 1 0 =
      (g : Matrix (Fin 2) (Fin 2) K) 1 0 * (h : Matrix (Fin 2) (Fin 2) K) 0 0 +
      (g : Matrix (Fin 2) (Fin 2) K) 1 1 * (h : Matrix (Fin 2) (Fin 2) K) 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma entry11_mul (K : Type*) [Field K] (g h : GL2 K) :
    ((g * h : GL2 K) : Matrix (Fin 2) (Fin 2) K) 1 1 =
      (g : Matrix (Fin 2) (Fin 2) K) 1 0 * (h : Matrix (Fin 2) (Fin 2) K) 0 1 +
      (g : Matrix (Fin 2) (Fin 2) K) 1 1 * (h : Matrix (Fin 2) (Fin 2) K) 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma X_mul_d_closed (K : Type*) [Field K] (g : GL2 K)
    (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) (u v : Kˣ) :
    X K (g * d K u v) = X K g * v := by
  have hc' : ((g * d K u v : GL2 K) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
    rw [entry_botLeft, hc, zero_mul]
  apply Units.ext
  simp only [Units.val_mul, X, Units.val_mk0, x_botRight K _ hc', x_botRight K g hc,
    entry_botRight]

private lemma X_mul_d_open (K : Type*) [Field K] (g : GL2 K)
    (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) (u v : Kˣ) :
    X K (g * d K u v) = X K g * u := by
  have hc' : ((g * d K u v : GL2 K) : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 := by
    rw [entry_botLeft]; exact mul_ne_zero hc u.ne_zero
  apply Units.ext
  simp only [Units.val_mul, X, Units.val_mk0, x_botLeft K _ hc', x_botLeft K g hc,
    entry_botLeft]

private lemma key_open_closed (K : Type*) [Field K] (g h : GL2 K)
    (hc1 : (h : Matrix (Fin 2) (Fin 2) K) 1 0 = 0)
    (hc2 : ((g * h : GL2 K) : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    X K (g * h) * X K h = X K g * det K h := by
  have hg : (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 := by
    intro h0
    exact hc2 (by rw [entry10_mul, hc1, h0]; ring)
  apply Units.ext
  simp only [Units.val_mul, X, Units.val_mk0, x_botLeft K (g * h) hc2,
    x_botRight K h hc1, x_botLeft K g hg, entry10_mul, hc1,
    Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  ring

private lemma key_closed_open (K : Type*) [Field K] (g h : GL2 K)
    (hc1 : (h : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0)
    (hc2 : ((g * h : GL2 K) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) :
    X K (g * h) * X K h = -(X K g * det K h) := by
  have hg : (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 := by
    intro h0
    have hgh : (g : Matrix (Fin 2) (Fin 2) K) 1 1 *
        (h : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
      have h2 : ((g * h : GL2 K) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := hc2
      rw [entry10_mul, h0, zero_mul, zero_add] at h2
      exact h2
    have hg11 : (g : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 0 := by
      intro h1
      have hdet := Matrix.GeneralLinearGroup.det_ne_zero g
      rw [Matrix.det_fin_two, h0, h1] at hdet
      simp at hdet
    exact (mul_ne_zero hg11 hc1) hgh
  have hrel : (g : Matrix (Fin 2) (Fin 2) K) 1 0 *
        (h : Matrix (Fin 2) (Fin 2) K) 0 0 +
      (g : Matrix (Fin 2) (Fin 2) K) 1 1 *
        (h : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
    rw [← entry10_mul]; exact hc2
  apply Units.ext
  simp only [Units.val_mul, Units.val_neg, X, Units.val_mk0,
    x_botRight K (g * h) hc2, x_botLeft K h hc1, x_botLeft K g hg,
    entry11_mul, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  linear_combination ((h : Matrix (Fin 2) (Fin 2) K) 1 1) * hrel

private lemma neg_mul_div (K : Type*) [Field K] (A d u v : Kˣ) :
    (-(A * d)) * u / (A * v * d) = -(u / v) := by
  apply Units.ext
  simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_neg]
  field_simp

private lemma div_inv_eq (K : Type*) [Field K] (u v : Kˣ) : v / u = (u / v)⁻¹ := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, inv_inv]

private lemma cancel_div (K : Type*) [Field K] (a b c : Kˣ) : a * b / (a * c) = b / c := by
  apply Units.ext
  simp only [Units.val_div_eq_div_val, Units.val_mul]
  field_simp

private lemma B_inv_neg (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (hAlt : ∀ a : Kˣ, B a a = 1)
    (hCub : ∀ a b : Kˣ, (B a b) ^ 3 = 1)
    (a : Kˣ) : B a⁻¹ (-a) = 1 := by
  rw [KubotaDefectSymbolAlgebra.inv_left K M B hL a (-a),
    KubotaDefectSymbolAlgebra.neg_self K M B hR hAlt hCub a]
  simp

private theorem defect_eq_factor
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (hAlt : ∀ a : Kˣ, B a a = 1)
    (hCub : ∀ a b : Kˣ, (B a b) ^ 3 = 1)
    (g h k : GL2 K) :
    defect K M B g h k =
      B (X K (g * h * k) * X K h / (X K (g * h) * X K (h * k)))
        (X K (g * h) * X K (h * k) / (X K g * X K k * det K h)) := by
  have hfac := kp_kubota_defect_symbol_algebra K M B hL hR hAlt
    (X K g) (X K h) (X K (h * k)) (X K (g * h)) (X K (g * h * k)) (X K k) (det K g) (det K h)
  rw [← hfac]
  unfold defect tau
  simp only [map_mul, mul_assoc]

theorem defect_n
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (hAlt : ∀ a : Kˣ, B a a = 1)
    (hCub : ∀ a b : Kˣ, (B a b) ^ 3 = 1)
    (g h : KubotaRankTwo.GL2 K) (t : K) :
    defect K M B g h (KubotaRankTwo.n K t) = 1 := by
  rw [defect_eq_factor K M B hL hR hAlt hCub g h (KubotaRankTwo.n K t)]
  simp only [X_n_mul, X_mul_n, X_n]
  rw [show X K (g * h) * X K h / (X K (g * h) * X K h) = 1 by
        rw [div_eq_mul_inv]; exact mul_inv_cancel _]
  exact KubotaDefectSymbolAlgebra.one_left K M B hL _

theorem defect_d
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (hAlt : ∀ a : Kˣ, B a a = 1)
    (hCub : ∀ a b : Kˣ, (B a b) ^ 3 = 1)
    (g h : KubotaRankTwo.GL2 K) (u v : Kˣ) :
    defect K M B g h (KubotaRankTwo.d K u v) = 1 := by
  rw [defect_eq_factor K M B hL hR hAlt hCub g h (KubotaRankTwo.d K u v), X_d]
  by_cases hc1 : (h : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · rw [X_mul_d_closed K h hc1]
    by_cases hc2 : ((g * h : GL2 K) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
    · rw [X_mul_d_closed K (g * h) hc2]
      rw [show X K (g * h) * v * X K h / (X K (g * h) * (X K h * v)) = 1 by
            rw [show X K (g * h) * v * X K h = X K (g * h) * (X K h * v) by
                  rw [mul_assoc, mul_comm v (X K h)]]
            exact div_self' _]
      exact KubotaDefectSymbolAlgebra.one_left K M B hL _
    · rw [X_mul_d_open K (g * h) hc2]
      rw [show X K (g * h) * (X K h * v) / (X K g * v * det K h) = 1 by
            rw [show X K (g * h) * (X K h * v) = (X K (g * h) * X K h) * v by
                  rw [mul_assoc],
                key_open_closed K g h hc1 hc2,
                show (X K g * det K h) * v = X K g * v * det K h by
                  rw [mul_assoc, mul_comm (det K h) v, ← mul_assoc]]
            exact div_self' _]
      rw [show X K (g * h) * u * X K h / (X K (g * h) * (X K h * v)) = u / v by
            rw [show X K (g * h) * u * X K h = (X K (g * h) * X K h) * u by
                  rw [mul_assoc, mul_comm u (X K h), ← mul_assoc],
                show X K (g * h) * (X K h * v) = (X K (g * h) * X K h) * v by
                  rw [mul_assoc],
                cancel_div K (X K (g * h) * X K h) u v]]
      exact KubotaDefectSymbolAlgebra.one_right K M B hR _
  · rw [X_mul_d_open K h hc1]
    by_cases hc2 : ((g * h : GL2 K) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
    · rw [X_mul_d_closed K (g * h) hc2]
      have h2 : X K (g * h) * (X K h * u) / (X K g * v * det K h) = -(u / v) := by
        rw [show X K (g * h) * (X K h * u) = (X K (g * h) * X K h) * u by
              rw [mul_assoc],
            key_closed_open K g h hc1 hc2,
            neg_mul_div K (X K g) (det K h) u v]
      have h1 : X K (g * h) * v * X K h / (X K (g * h) * (X K h * u)) = (u / v)⁻¹ := by
        rw [show X K (g * h) * v * X K h = (X K (g * h) * X K h) * v by
              rw [mul_assoc, mul_comm v (X K h), ← mul_assoc],
            show X K (g * h) * (X K h * u) = (X K (g * h) * X K h) * u by
              rw [mul_assoc],
            cancel_div K (X K (g * h) * X K h) v u,
            div_inv_eq K u v]
      rw [h1, h2]
      exact B_inv_neg K M B hL hR hAlt hCub (u / v)
    · rw [X_mul_d_open K (g * h) hc2]
      rw [show X K (g * h) * u * X K h / (X K (g * h) * (X K h * u)) = 1 by
            rw [show X K (g * h) * u * X K h = X K (g * h) * (X K h * u) by
                  rw [mul_assoc, mul_comm u (X K h)]]
            exact div_self' _]
      exact KubotaDefectSymbolAlgebra.one_left K M B hL _

theorem tau_one_right
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (g : KubotaRankTwo.GL2 K) : tau K M B g 1 = 1 := by
  unfold tau
  simp only [mul_one, X_one, one_mul]
  rw [show X K g / X K g = 1 by rw [div_eq_mul_inv]; exact mul_inv_cancel _]
  exact KubotaDefectSymbolAlgebra.one_left K M B hL _

theorem tau_n_mul_mul_n
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M) (g h : KubotaRankTwo.GL2 K) (t t' : K) :
    tau K M B (KubotaRankTwo.n K t * g) (h * KubotaRankTwo.n K t') =
      tau K M B g h := by
  unfold tau
  rw [← mul_assoc (n K t * g) h (n K t')]
  rw [X_n_mul_mul_n, X_n_mul, X_mul_n]
  simp only [map_mul, det_n, one_mul]

end KubotaElementaryLastArgument
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.WeylBoundaryDefect
section






namespace DedekindZetaZeroFree
namespace KubotaWeylBoundaryCells

open KubotaRankTwo KubotaDefectSymbolAlgebra
open scoped Classical

private theorem x_w (K : Type*) [Field K] (g : GL2 K) :
    x K (g * w K) =
      if (g : Matrix (Fin 2) (Fin 2) K) 1 1 = 0 then
        -(g : Matrix (Fin 2) (Fin 2) K) 1 0 else
        (g : Matrix (Fin 2) (Fin 2) K) 1 1 := by
  classical
  simp [x, Matrix.mul_apply]

private theorem factor (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (hAlt : ∀ a : Kˣ, B a a = 1) (g h : GL2 K) :
    KubotaElementaryLastArgument.defect K M B g h (w K) =
      B (X K (g * h * w K) * X K h / (X K (g * h) * X K (h * w K)))
        (X K (g * h) * X K (h * w K) / (X K g * det K h)) := by
  unfold KubotaElementaryLastArgument.defect KubotaElementaryLastArgument.tau
  simp only [map_mul, X_w, one_mul, mul_assoc]
  simpa only [one_mul, mul_one, mul_assoc] using
    kp_kubota_defect_symbol_algebra K M B hL hR hAlt
      (X K g) (X K h) (X K (h * w K)) (X K (g * h))
      (X K (g * (h * w K))) 1 (det K g) (det K h)

theorem defect_w_boundary
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (hAlt : ∀ a : Kˣ, B a a = 1)
    (hCub : ∀ a b : Kˣ, (B a b) ^ 3 = 1)
    (g h : KubotaRankTwo.GL2 K)
    (hBoundary :
      (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ∨
      (h : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ∨
      (h : Matrix (Fin 2) (Fin 2) K) 1 1 = 0 ∨
      (g * h : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ∨
      (g * h : Matrix (Fin 2) (Fin 2) K) 1 1 = 0) :
    KubotaElementaryLastArgument.defect K M B g h (KubotaRankTwo.w K) = 1 := by
  let c : K := (g : Matrix (Fin 2) (Fin 2) K) 1 0
  let d : K := (g : Matrix (Fin 2) (Fin 2) K) 1 1
  let e : K := (h : Matrix (Fin 2) (Fin 2) K) 1 0
  let f : K := (h : Matrix (Fin 2) (Fin 2) K) 1 1
  let C : K := (g * h : Matrix (Fin 2) (Fin 2) K) 1 0
  let D : K := (g * h : Matrix (Fin 2) (Fin 2) K) 1 1
  let q : K := (det K h : Kˣ)
  let r := X K g
  let x0 := X K h
  let y := X K (h * w K)
  let z := X K (g * h)
  let t := X K (g * h * w K)
  have hC : C = c * (h : Matrix (Fin 2) (Fin 2) K) 0 0 + d * e := by
    simp [C, c, d, e, Matrix.mul_apply]
  have hD : D = c * (h : Matrix (Fin 2) (Fin 2) K) 0 1 + d * f := by
    simp [D, c, d, f, Matrix.mul_apply]
  have hrel : C * f - D * e = c * q := by
    rw [hC, hD]
    simp only [q, det, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    ring
  have hq : q ≠ 0 := (det K h).ne_zero
  have hr : (r : K) = if c = 0 then d else c := rfl
  have hx : (x0 : K) = if e = 0 then f else e := rfl
  have hy : (y : K) = if f = 0 then -e else f := by
    exact x_w K h
  have hz : (z : K) = if C = 0 then D else C := rfl
  have ht : (t : K) = if D = 0 then -C else D := by
    exact x_w K (g * h)
  have hfac : KubotaElementaryLastArgument.defect K M B g h (w K) =
      B (t * x0 / (z * y)) (z * y / (r * det K h)) := by
    exact factor K M B hL hR hAlt g h
  rw [hfac]
  by_cases hc : c = 0
  · have hd : d ≠ 0 := bottomRight_ne_zero K g hc
    have hC' : C = d * e := by rw [hC, hc]; ring
    have hD' : D = d * f := by rw [hD, hc]; ring
    have hslot : t * x0 / (z * y) = 1 := by
      apply Units.ext
      simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_one]
      rw [hx, hy, hz, ht, hC', hD']
      by_cases he : e = 0 <;> by_cases hf : f = 0
      · exact False.elim ((x_ne_zero K h) (by simp [x, e, f, he, hf]))
      · simp [he, hf, hd]
      · simp [he, hf, hd]
      · simp only [if_neg he, if_neg hf, if_neg (mul_ne_zero hd he),
          if_neg (mul_ne_zero hd hf)]
        field_simp
    rw [hslot]
    exact one_left K M B hL _
  by_cases he : e = 0
  · have hf : f ≠ 0 := bottomRight_ne_zero K h he
    have hCne : C ≠ 0 := by
      intro hzero
      have hh := hrel
      rw [hzero, he] at hh
      simp only [zero_mul, mul_zero, sub_zero] at hh
      exact mul_ne_zero hc hq hh.symm
    have hslot : z * y / (r * det K h) = 1 := by
      apply Units.ext
      simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_one]
      rw [hz, hy, hr, if_neg hCne, if_neg hf, if_neg hc]
      change C * f / (c * q) = 1
      apply (div_eq_one_iff_eq (mul_ne_zero hc hq)).2
      simpa [he] using hrel
    rw [hslot]
    exact one_right K M B hR _
  by_cases hf : f = 0
  · have hDne : D ≠ 0 := by
      intro hzero
      have hh := hrel
      rw [hzero, hf] at hh
      simp only [zero_mul, mul_zero, sub_zero] at hh
      exact mul_ne_zero hc hq hh.symm
    have hslot : t * x0 / (z * y) = -(z * y / (r * det K h))⁻¹ := by
      apply Units.ext
      simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val]
      rw [ht, hx, hy, hr, if_neg hDne, if_neg he, if_pos hf, if_neg hc]
      change D * e / ((z : K) * -e) = -(((z : K) * -e / (c * q))⁻¹)
      have hh : -(D * e) = c * q := by simpa [hf] using hrel
      rw [← hh]
      field_simp
    rw [hslot, show -(z * y / (r * det K h))⁻¹ =
        (-1) * (z * y / (r * det K h))⁻¹ by simp,
      hL, neg_one_left K M B hL hCub, inv_left K M B hL, hAlt]
    simp
  rcases hBoundary with hzero | hzero | hzero | hCzero | hDzero
  · exact (hc hzero).elim
  · exact (he hzero).elim
  · exact (hf hzero).elim
  · change C = 0 at hCzero
    have hDne : D ≠ 0 := bottomRight_ne_zero K (g * h) hCzero
    have hslot : z * y / (r * det K h) = -(t * x0 / (z * y))⁻¹ := by
      apply Units.ext
      simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_neg,
        Units.val_inv_eq_inv_val]
      rw [hz, ht, hx, hy, hr, if_pos hCzero, if_neg hDne,
        if_neg he, if_neg hf, if_neg hc]
      change D * f / (c * q) = -((D * e / (D * f))⁻¹)
      have hh : -(D * e) = c * q := by simpa [hCzero] using hrel
      rw [← hh]
      field_simp
    rw [hslot, show -(t * x0 / (z * y))⁻¹ =
        (t * x0 / (z * y))⁻¹ * (-1) by simp,
      hR, inv_right K M B hR, hAlt, neg_one_right K M B hR hCub]
    simp
  · change D = 0 at hDzero
    have hCne : C ≠ 0 := by
      intro hzero
      have hh := hrel
      rw [hzero, hDzero] at hh
      simp only [zero_mul, sub_zero] at hh
      exact mul_ne_zero hc hq hh.symm
    have hslot : z * y / (r * det K h) = 1 := by
      apply Units.ext
      simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_one]
      rw [hz, hy, hr, if_neg hCne, if_neg hf, if_neg hc]
      change C * f / (c * q) = 1
      apply (div_eq_one_iff_eq (mul_ne_zero hc hq)).2
      simpa [hDzero] using hrel
    rw [hslot]
    exact one_right K M B hR _

end KubotaWeylBoundaryCells
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.WeylOpenCellDefect
section






namespace DedekindZetaZeroFree
namespace KubotaWeylOpenCell

theorem defect_w_open
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (hAlt : ∀ a : Kˣ, B a a = 1)
    (hCub : ∀ a b : Kˣ, (B a b) ^ 3 = 1)
    (hSt : ∀ (a : Kˣ) (ha : (a : K) ≠ 1),
      B a (Units.mk0 (1 - (a : K)) (sub_ne_zero.mpr (Ne.symm ha))) = 1)
    (g h : KubotaRankTwo.GL2 K)
    (hg21 : (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0)
    (hh21 : (h : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0)
    (hh22 : (h : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 0)
    (hgh21 : (g * h : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0)
    (hgh22 : (g * h : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 0) :
    KubotaElementaryLastArgument.defect K M B g h (KubotaRankTwo.w K) = 1 := by
  classical
  let c : Kˣ := Units.mk0 ((g : Matrix (Fin 2) (Fin 2) K) 1 0) hg21
  let e : Kˣ := Units.mk0 ((h : Matrix (Fin 2) (Fin 2) K) 1 0) hh21
  let f : Kˣ := Units.mk0 ((h : Matrix (Fin 2) (Fin 2) K) 1 1) hh22
  let C : Kˣ := Units.mk0 ((g * h : Matrix (Fin 2) (Fin 2) K) 1 0) hgh21
  let D : Kˣ := Units.mk0 ((g * h : Matrix (Fin 2) (Fin 2) K) 1 1) hgh22
  let q := KubotaRankTwo.det K h
  have xg : KubotaRankTwo.X K g = c := by
    apply Units.ext
    simp [KubotaRankTwo.X, KubotaRankTwo.x, c, hg21]
  have xh : KubotaRankTwo.X K h = e := by
    apply Units.ext
    simp [KubotaRankTwo.X, KubotaRankTwo.x, e, hh21]
  have xgh : KubotaRankTwo.X K (g * h) = C := by
    apply Units.ext
    simp [KubotaRankTwo.X, KubotaRankTwo.x, C, hgh21]
  have xhw : KubotaRankTwo.X K (h * KubotaRankTwo.w K) = f := by
    apply Units.ext
    simp [KubotaRankTwo.X, KubotaRankTwo.x, f, Matrix.mul_apply, hh22]
  have xghw : KubotaRankTwo.X K (g * h * KubotaRankTwo.w K) = D := by
    apply Units.ext
    have hb : ((g * h * KubotaRankTwo.w K : KubotaRankTwo.GL2 K) :
        Matrix (Fin 2) (Fin 2) K) 1 0 =
        (g * h : Matrix (Fin 2) (Fin 2) K) 1 1 := by
      simp [Matrix.mul_apply]
    change KubotaRankTwo.x K (g * h * KubotaRankTwo.w K) =
      (g * h : Matrix (Fin 2) (Fin 2) K) 1 1
    simp [KubotaRankTwo.x, hb, hgh22]
  have rel : (C : K) * (f : K) - (D : K) * (e : K) = (c : K) * (q : K) := by
    simp [C, D, c, e, f, q, KubotaRankTwo.det,
      Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, Matrix.mul_apply]
    ring
  let s : Kˣ := c * q / (C * f)
  let a : Kˣ := D * e / (C * f)
  have ha : (a : K) = 1 - (s : K) := by
    dsimp [a, s]
    simp only [Units.val_div_eq_div_val, Units.val_mul]
    field_simp
    linear_combination -rel
  have hs : (s : K) ≠ 1 := by
    intro hs
    have := a.ne_zero
    rw [ha, hs, sub_self] at this
    exact this rfl
  have st : B s a = 1 := by
    have ae : a = Units.mk0 (1 - (s : K)) (sub_ne_zero.mpr (Ne.symm hs)) :=
      Units.ext ha
    rw [ae]
    exact hSt s hs
  have cancel : B a s⁻¹ = 1 := by
    rw [KubotaDefectSymbolAlgebra.inv_right K M B hR,
      KubotaDefectSymbolAlgebra.skew_symmetry K M B hL hR hAlt a s, st]
    simp
  unfold KubotaElementaryLastArgument.defect KubotaElementaryLastArgument.tau
  rw [← mul_assoc g h (KubotaRankTwo.w K)]
  rw [xg, xh, xgh, xhw, xghw, KubotaRankTwo.X_w, map_mul]
  have hf := kp_kubota_defect_symbol_algebra K M B hL hR hAlt
    c e f C D (1 : Kˣ) (KubotaRankTwo.det K g) q
  simp only [one_mul] at hf ⊢
  rw [hf]
  simpa [a, s, q] using cancel

end KubotaWeylOpenCell
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.FourTermDefectPropagation
section







namespace DedekindZetaZeroFree
namespace KubotaThirdArgumentPropagation

def defect
    (G : Type*) [Monoid G] (M : Type*) [CommGroup M]
    (f : G → G → M) (g h k : G) : M :=
  f g h * f (g * h) k / (f h k * f g (h * k))

def Good
    (G : Type*) [Monoid G] (M : Type*) [CommGroup M]
    (f : G → G → M) (k : G) : Prop :=
  ∀ g h : G, defect G M f g h k = 1

theorem four_term
    (G : Type*) [Monoid G] (M : Type*) [CommGroup M]
    (f : G → G → M) (g h k l : G) :
    defect G M f g h k * defect G M f g (h * k) l *
        defect G M f h k l =
      defect G M f (g * h) k l * defect G M f g h (k * l) := by
  simp only [defect, mul_assoc, ← mul_div_mul_comm]
  rw [div_eq_div_iff_mul_eq_mul]
  simp only [mul_assoc, mul_left_comm, mul_comm]

theorem good_mul
    (G : Type*) [Monoid G] (M : Type*) [CommGroup M]
    (f : G → G → M) (k l : G)
    (hk : Good G M f k) (hl : Good G M f l) :
    Good G M f (k * l) := by
  intro g h
  have H := four_term G M f g h k l
  simpa only [hk g h, hl g (h * k), hl h k, hl (g * h) k,
    one_mul] using H.symm

theorem defect_eq_one_iff
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M) (g h k : KubotaRankTwo.GL2 K) :
    KubotaElementaryLastArgument.defect K M B g h k = 1 ↔
      KubotaElementaryLastArgument.tau K M B g h *
          KubotaElementaryLastArgument.tau K M B (g * h) k =
        KubotaElementaryLastArgument.tau K M B h k *
          KubotaElementaryLastArgument.tau K M B g (h * k) := by
  exact div_eq_one

theorem tau_cocycle
    (K : Type*) [Field K] (M : Type*) [CommGroup M]
    (B : Kˣ → Kˣ → M)
    (hL : ∀ a b c : Kˣ, B (a * b) c = B a c * B b c)
    (hR : ∀ a b c : Kˣ, B a (b * c) = B a b * B a c)
    (hAlt : ∀ a : Kˣ, B a a = 1)
    (hCub : ∀ a b : Kˣ, (B a b) ^ 3 = 1)
    (hSt : ∀ (a : Kˣ) (ha : (a : K) ≠ 1),
      B a (Units.mk0 (1 - (a : K)) (sub_ne_zero.mpr (Ne.symm ha))) = 1)
    (g h k : KubotaRankTwo.GL2 K) :
    KubotaElementaryLastArgument.tau K M B g h *
        KubotaElementaryLastArgument.tau K M B (g * h) k =
      KubotaElementaryLastArgument.tau K M B h k *
        KubotaElementaryLastArgument.tau K M B g (h * k) := by
  classical
  let f := KubotaElementaryLastArgument.tau K M B
  have hn (t : K) : Good (KubotaRankTwo.GL2 K) M f (KubotaRankTwo.n K t) :=
    fun a b => KubotaElementaryLastArgument.defect_n K M B hL hR hAlt hCub a b t
  have hd (u v : Kˣ) : Good (KubotaRankTwo.GL2 K) M f (KubotaRankTwo.d K u v) :=
    fun a b => KubotaElementaryLastArgument.defect_d K M B hL hR hAlt hCub a b u v
  have hw : Good (KubotaRankTwo.GL2 K) M f (KubotaRankTwo.w K) := by
    intro a b
    by_cases hBoundary :
        (a : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ∨
        (b : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ∨
        (b : Matrix (Fin 2) (Fin 2) K) 1 1 = 0 ∨
        (a * b : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ∨
        (a * b : Matrix (Fin 2) (Fin 2) K) 1 1 = 0
    · exact KubotaWeylBoundaryCells.defect_w_boundary K M B hL hR hAlt hCub a b hBoundary
    · push_neg at hBoundary
      exact KubotaWeylOpenCell.defect_w_open K M B hL hR hAlt hCub hSt a b
        hBoundary.1 hBoundary.2.1 hBoundary.2.2.1 hBoundary.2.2.2.1 hBoundary.2.2.2.2
  have hk : Good (KubotaRankTwo.GL2 K) M f k := by
    by_cases hc : (k : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
    · rw [KubotaRankTwo.bruhat_closed K k hc]
      exact good_mul _ M f _ _ (hd _ _) (hn _)
    · rw [KubotaRankTwo.bruhat_open K k hc]
      exact good_mul _ M f _ _
        (good_mul _ M f _ _ (good_mul _ M f _ _ (hn _) (hd _ _)) hw) (hn _)
  exact (defect_eq_one_iff K M B g h k).mp (hk g h)

end KubotaThirdArgumentPropagation

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Cubic.TranslatedChartTopology
section






namespace DedekindZetaZeroFree.CubicCoverTranslatedCharts

open Set Topology

variable {G H : Type*} [Group G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H]

def topology (s : H →* G) : TopologicalSpace G where
  IsOpen U := ∀ g, IsOpen ((fun h => g * s h) ⁻¹' U)
  isOpen_univ := by intro g; simp
  isOpen_inter := by
    intro U V hU hV g
    simpa only [preimage_inter] using (hU g).inter (hV g)
  isOpen_sUnion := by
    intro S hS g
    rw [preimage_sUnion]
    exact isOpen_biUnion (fun U hU => hS U hU g)

theorem isOpenEmbedding (s : H →* G) (hs : Function.Injective s) (g : G) :
    letI := topology s
    IsOpenEmbedding (fun h => g * s h) := by
  letI := topology s
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_def.mpr (fun U hU => hU g)
  · intro x y hxy
    exact hs (mul_left_cancel hxy)
  · intro U hU
    intro t
    by_cases hex : ∃ k u, u ∈ U ∧ t * s k = g * s u
    · obtain ⟨k₀, u₀, hu₀, he⟩ := hex
      have htr : ∀ k, t * s k = g * s (u₀ * k₀⁻¹ * k) := by
        intro k
        have ht : t = g * s u₀ * (s k₀)⁻¹ := (eq_mul_inv_iff_mul_eq).mpr he
        rw [ht]
        simp only [map_mul, map_inv]
        simp only [mul_assoc]
      have heq : (fun k => t * s k) ⁻¹' ((fun h => g * s h) '' U) =
          (fun k => u₀ * k₀⁻¹ * k) ⁻¹' U := by
        ext k
        simp only [mem_preimage, mem_image, htr]
        constructor
        · rintro ⟨u, hu, heq⟩
          have := hs (mul_left_cancel heq)
          simpa only [← this] using hu
        · intro hk
          exact ⟨_, hk, rfl⟩
      rw [heq]
      exact hU.preimage (continuous_const.mul continuous_id)
    · have heq : (fun k => t * s k) ⁻¹' ((fun h => g * s h) '' U) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro k ⟨u, hu, he⟩
        exact hex ⟨k, u, hu, he.symm⟩
      rw [heq]
      exact isOpen_empty

theorem continuous_left (s : H →* G) (g : G) :
    letI := topology s
    Continuous (fun x => g * x) := by
  letI := topology s
  apply continuous_def.mpr
  intro U hU t
  simpa only [preimage_preimage, Function.comp_def, mul_assoc] using hU (g * t)

def leftHomeomorph (s : H →* G) (g : G) :
    letI := topology s
    G ≃ₜ G :=
  letI := topology s
  { Equiv.mulLeft g with
    continuous_toFun := continuous_left s g
    continuous_invFun := continuous_left s g⁻¹ }

theorem topologicalGroup (s : H →* G) (hs : Function.Injective s)
    (hconj : letI := topology s
      ∀ g : G, Filter.Tendsto (fun x => g * x * g⁻¹) (nhds 1) (nhds 1)) :
    letI := topology s
    IsTopologicalGroup G := by
  letI := topology s
  have ho : IsOpenEmbedding (s : H → G) := by
    simpa only [one_mul] using isOpenEmbedding s hs 1
  have hn : Filter.map s (nhds 1) = nhds 1 := by
    simpa only [map_one] using ho.map_nhds_eq 1
  apply IsTopologicalGroup.of_nhds_one _ _ _ hconj
  · conv_lhs => rw [← hn, Filter.prod_map_map_eq]
    apply Filter.tendsto_map'_iff.mpr
    simpa only [Function.comp_def, Function.uncurry, Prod.map_fst, Prod.map_snd,
      ← map_mul, map_one, nhds_prod_eq, one_mul] using (ho.continuous.tendsto 1).comp
        (by simpa only [one_mul, nhds_prod_eq] using
          (continuous_mul : Continuous (fun p : H × H => p.1 * p.2)).tendsto (1, 1))
  · conv_lhs => rw [← hn]
    apply Filter.tendsto_map'_iff.mpr
    simpa only [Function.comp_def, ← map_inv, map_one] using
      (ho.continuous.tendsto 1).comp (by simpa using
        (continuous_inv : Continuous (fun x : H => x⁻¹)).tendsto 1)
  · intro g
    have hh := ((leftHomeomorph s g).map_nhds_eq 1).symm
    change nhds (g * (1 : G)) = Filter.map (fun x => g * x) (nhds 1) at hh
    simpa only [mul_one] using hh

theorem conjugation_tendsto (s : H →* G) (hs : Function.Injective s) (g : G)
    (J : Subgroup H) (hJ : IsOpen (J : Set H)) (c : J → H) (hc : Continuous c)
    (he : ∀ k : J, g * s k.val * g⁻¹ = s (c k)) :
    letI := topology s
    Filter.Tendsto (fun x => g * x * g⁻¹) (nhds 1) (nhds 1) := by
  letI := topology s
  have ho : IsOpenEmbedding (s : H → G) := by
    simpa only [one_mul] using isOpenEmbedding s hs 1
  have hj := ho.comp hJ.isOpenEmbedding_subtypeVal
  have hc1 : c 1 = 1 := by
    apply hs
    simpa only [OneMemClass.coe_one, map_one, mul_one, mul_inv_cancel] using (he 1).symm
  have ht : Filter.Tendsto (s ∘ c) (nhds 1) (nhds 1) := by
    simpa only [Function.comp_apply, hc1, map_one] using
      (ho.continuous.comp hc).tendsto 1
  have hfun : (fun x => g * x * g⁻¹) ∘ (s ∘ Subtype.val : J → G) = s ∘ c := by
    funext k
    exact he k
  have hh := hj.tendsto_nhds_iff'.mp (hfun ▸ ht)
  simpa only [Function.comp_apply, OneMemClass.coe_one, map_one] using hh

end DedekindZetaZeroFree.CubicCoverTranslatedCharts

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.LiftedBruhatWordEvaluation
section







noncomputable section
namespace DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

theorem representation_bruhat {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (ell : V →ₗ[ℂ] ℂ) (b : V)
    (a w n n' a' l z a'' : G) (ψ c : ℂ)
    (hword : a * w * n = n' * (a * a') * l)
    (hl : ρ l b = b)
    (hroot : ∀ v, ell (ρ n' v) = ψ * ell v)
    (hprod : a * a' = z * a'')
    (hz : ∀ v, ρ z v = c • v) :
    ell (ρ (a * w * n) b) = ψ * c * ell (ρ a'' b) := by
  rw [hword, hprod]
  simp only [map_mul, Module.End.mul_apply, hl, hroot, hz, map_smul, smul_eq_mul]
  ring

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end
