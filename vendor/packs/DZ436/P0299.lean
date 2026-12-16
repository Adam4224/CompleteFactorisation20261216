-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0283
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Algebra.MvPolynomial.Funext
public import DZ436.P0294
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Topology.Algebra.StarSubalgebra
public import DZ436.P0277

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.HarmonicKTypeDimension
section









namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum
open KPCplxCharacterHaar
open scoped BigOperators

namespace CompactDimension
open MvPolynomial

noncomputable def radiusQuadratic : MvPolynomial (Fin 3) ℂ :=
  ∑ i : Fin 3, MvPolynomial.X i ^ 2

private lemma deriv_radius (i : Fin 3) :
    pderiv i radiusQuadratic = 2 * X i := by
  classical
  simp only [radiusQuadratic, map_sum, pderiv_pow, pderiv_X, pow_one]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji; simp [Pi.single_eq_of_ne hji]
  · simp
private lemma radius_homogeneous : radiusQuadratic.IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i hi
  exact isHomogeneous_X_pow i 2
private lemma lap_radius_mul (q : MvPolynomial (Fin 3) ℂ) :
    polynomialLaplacian (radiusQuadratic * q) =
      radiusQuadratic * polynomialLaplacian q + 6 * q +
        4 * ∑ i : Fin 3, X i * pderiv i q := by
  change (∑ i : Fin 3, pderiv i (pderiv i (radiusQuadratic * q))) = _
  have hc (i : Fin 3) : pderiv i (2 : MvPolynomial (Fin 3) ℂ) = 0 := by
    simpa only [map_ofNat] using (pderiv_C (a := (2 : ℂ)) (i := i))
  simp only [pderiv_mul, deriv_radius, map_add, hc, pderiv_X_self]
  change _ = radiusQuadratic * (∑ i : Fin 3, pderiv i (pderiv i q)) + _ + _
  simp only [Fin.sum_univ_three]
  ring
private lemma lap_radius_hom {q : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hq : q.IsHomogeneous d) :
    polynomialLaplacian (radiusQuadratic * q) =
      radiusQuadratic * polynomialLaplacian q +
        (2 * (2 * (d : ℂ) + 3)) • q := by
  rw [lap_radius_mul, hq.sum_X_mul_pderiv]
  simp only [nsmul_eq_mul, smul_eq_C_mul, map_mul, map_add, map_ofNat, map_one, C_eq_coe_nat]
  ring

private theorem laplacian_radius_pow {q : MvPolynomial (Fin 3) ℂ} {degree : ℕ}
    (hq : q.IsHomogeneous degree) (k : ℕ) :
    polynomialLaplacian (radiusQuadratic ^ k * q) =
      radiusQuadratic ^ k * polynomialLaplacian q +
        (2 * (k : ℂ) * (2 * (degree : ℂ) + 2 * (k : ℂ) + 1)) •
          (radiusQuadratic ^ (k - 1) * q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh : (radiusQuadratic ^ k * q).IsHomogeneous (2 * k + degree) :=
      (radius_homogeneous.pow k).mul hq
    rw [pow_succ', mul_assoc, lap_radius_hom hh, ih]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ,
      Nat.add_sub_cancel, smul_eq_C_mul, map_mul, map_add, map_ofNat, map_one, C_eq_coe_nat]
    cases k with
    | zero => simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul,
        zero_add, add_zero, map_zero, pow_one]; ring
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

private lemma lap_hom {p : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) : (polynomialLaplacian p).IsHomogeneous (n - 2) := by
  change (∑ i : Fin 3, pderiv i (pderiv i p)).IsHomogeneous _
  apply IsHomogeneous.sum
  intro i hi
  simpa only [Nat.sub_sub] using hp.pderiv.pderiv (i := i)
private lemma lap_low {p : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hp : p.IsHomogeneous n) (hn : n ≤ 1) : polynomialLaplacian p = 0 := by
  have hzero {q : MvPolynomial (Fin 3) ℂ} (hq : q.IsHomogeneous 0) (i : Fin 3) :
      pderiv i q = 0 := by
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hq
    rw [hq, pderiv_C]
  change (∑ i : Fin 3, pderiv i (pderiv i p)) = 0
  apply Finset.sum_eq_zero
  intro i hi
  apply hzero
  simpa only [Nat.sub_eq_zero_of_le hn] using hp.pderiv (i := i)
private lemma harmonic_smul {p : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hp : p ∈ harmonicPolynomials n) (c : ℂ) : c • p ∈ harmonicPolynomials n :=
  (harmonicPolynomials n).smul_mem c hp
private lemma radial_inverse {p : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hp : p ∈ harmonicPolynomials n) (k : ℕ) :
    polynomialLaplacian (radiusQuadratic ^ (k + 1) *
      ((2 * ((k + 1 : ℕ) : ℂ) * (2 * (n : ℂ) + 2 * ((k + 1 : ℕ) : ℂ) + 1))⁻¹ • p)) =
      radiusQuadratic ^ k * p := by
  let c : ℂ := 2 * ((k + 1 : ℕ) : ℂ) * (2 * (n : ℂ) + 2 * ((k + 1 : ℕ) : ℂ) + 1)
  have hc : c ≠ 0 := by
    dsimp [c]
    norm_cast
  have hh := harmonic_smul hp c⁻¹
  rw [laplacian_radius_pow hh.1]
  have hz : polynomialLaplacian (c⁻¹ • p) = 0 := hh.2
  change polynomialLaplacian (c⁻¹ • p) = 0 at hz
  change _ + c • (radiusQuadratic ^ (k + 1 - 1) * (c⁻¹ • p)) = _
  rw [hz]
  simp only [mul_zero, zero_add, Nat.add_sub_cancel, mul_smul_comm,
    smul_smul, mul_inv_cancel₀ hc, one_smul]

private theorem homogeneous_fischer {p : MvPolynomial (Fin 3) ℂ} {degree : ℕ}
    (hp : p.IsHomogeneous degree) :
    ∃ h : ℕ → MvPolynomial (Fin 3) ℂ,
      (∀ k ≤ degree / 2, h k ∈ harmonicPolynomials (degree - 2 * k)) ∧
      p = ∑ k ∈ Finset.range (degree / 2 + 1), radiusQuadratic ^ k * h k := by
  classical
  induction degree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases hd : d ≤ 1
    · refine ⟨fun _ => p, ?_, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by omega
        subst k
        exact ⟨hp, lap_low hp hd⟩
      · have hd0 : d / 2 = 0 := by omega
        simp [hd0]
    · obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
      have hl : (polynomialLaplacian p).IsHomogeneous n := by
        simpa using lap_hom hp
      obtain ⟨h, hh, he⟩ := ih n (by omega) hl
      let c (k : ℕ) : ℂ :=
        2 * ((k + 1 : ℕ) : ℂ) * (2 * ((n - 2 * k : ℕ) : ℂ) + 2 * ((k + 1 : ℕ) : ℂ) + 1)
      let g (k : ℕ) : MvPolynomial (Fin 3) ℂ := (c k)⁻¹ • h k
      let r : MvPolynomial (Fin 3) ℂ :=
        ∑ k ∈ Finset.range (n / 2 + 1), radiusQuadratic ^ (k + 1) * g k
      have hg (k : ℕ) (hk : k ≤ n / 2) : g k ∈ harmonicPolynomials (n - 2 * k) :=
        harmonic_smul (hh k hk) _
      have hr : r.IsHomogeneous (n + 2) := by
        apply IsHomogeneous.sum
        intro k hk
        have hk' : k < n / 2 + 1 := Finset.mem_range.mp hk
        have hb : 2 * k ≤ n := by omega
        have hs := (radius_homogeneous.pow (k + 1)).mul (hg k (by omega)).1
        convert hs using 1 <;> omega
      have hrl : polynomialLaplacian r = polynomialLaplacian p := by
        dsimp [r]
        rw [map_sum]
        rw [he]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k < n / 2 + 1 := Finset.mem_range.mp hk
        exact radial_inverse (hh k (by omega)) k
      have hediv : (n + 2) / 2 = n / 2 + 1 := by omega
      refine ⟨fun k => if k = 0 then p - r else g (k - 1), ?_, ?_⟩
      · intro k hk
        by_cases hk0 : k = 0
        · subst k
          simp only [ite_true, mul_zero, Nat.sub_zero]
          exact ⟨hp.sub hr, by change polynomialLaplacian (p - r) = 0; rw [map_sub, hrl, sub_self]⟩
        · simp only [hk0, ite_false]
          convert hg (k - 1) (by omega) using 1
          congr 1
          omega
      · have hediv : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
        rw [hediv, Finset.sum_range_succ']
        simp only [pow_zero, ite_true, one_mul, Nat.add_eq_zero_iff, Nat.one_ne_zero,
          and_false, ite_false, Nat.add_sub_cancel]
        change p = r + (p - r)
        ring

noncomputable def homogeneousSphereBasis (ℓ : ℕ) :
    Module.Basis {d : Fin 3 →₀ ℕ | d.degree = ℓ} ℂ
      (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ ℓ) :=
  (MvPolynomial.basisRestrictSupport ℂ {d : Fin 3 →₀ ℕ | d.degree = ℓ}).map
    (LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported (Fin 3) ℂ ℓ).symm)
private theorem homogeneousSphere_finrank (ℓ : ℕ) :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ ℓ) = Nat.multichoose 3 ℓ := by
  classical
  letI := (Finsupp.finite_of_degree_eq (σ := Fin 3) ℓ).fintype
  rw [Module.finrank_eq_card_basis (homogeneousSphereBasis ℓ)]
  have he : {d : Fin 3 →₀ ℕ | d.degree = ℓ} ≃
      ↥((Finset.univ : Finset (Fin 3)).finsuppAntidiag ℓ) :=
    Equiv.Set.congr (by
      ext d
      simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum])
  rw [Fintype.card_congr he, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_multichoose]
  simp

theorem polynomialLaplacian_homogeneous {p : MvPolynomial (Fin 3) ℂ} {ℓ : ℕ}
    (hp : p.IsHomogeneous ℓ) : (polynomialLaplacian p).IsHomogeneous (ℓ - 2) := by
  change (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i p)).IsHomogeneous _
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  simpa only [Nat.sub_sub] using hp.pderiv.pderiv (i := i)
noncomputable def homogeneousLaplacian (ℓ : ℕ) :
    (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (ℓ + 2)) →ₗ[ℂ]
    (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ ℓ) :=
  (polynomialLaplacian.comp (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (ℓ + 2)).subtype).codRestrict
    _ (fun p => by simpa using polynomialLaplacian_homogeneous p.property)
noncomputable def harmonicLaplacianKerEquiv (ℓ : ℕ) :
    harmonicPolynomials (ℓ + 2) ≃ₗ[ℂ] (homogeneousLaplacian ℓ).ker where
  toFun p := ⟨⟨p.val, p.property.1⟩, by
    apply Subtype.ext
    exact p.property.2⟩
  invFun p := ⟨p.val.val, ⟨p.val.property, by
    have hh := p.property
    exact congrArg Subtype.val hh⟩⟩
  left_inv p := rfl
  right_inv p := rfl
  map_add' p q := rfl
  map_smul' c p := rfl
private theorem harmonic_finrank_of_laplacian_surjective (ℓ : ℕ)
    (h : Function.Surjective (homogeneousLaplacian ℓ)) :
    Module.finrank ℂ (harmonicPolynomials (ℓ + 2)) + Nat.multichoose 3 ℓ =
      Nat.multichoose 3 (ℓ + 2) := by
  letI : Module.Finite ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (ℓ + 2)) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin 3) ℂ (ℓ + 2))
  have hh := LinearMap.finrank_range_add_finrank_ker (homogeneousLaplacian ℓ)
  rw [LinearMap.range_eq_top.mpr h, finrank_top,
    homogeneousSphere_finrank, ← (harmonicLaplacianKerEquiv ℓ).finrank_eq] at hh
  simpa [homogeneousSphere_finrank, Nat.add_comm] using hh

private theorem homogeneous_zero_pderiv {p : MvPolynomial (Fin 3) ℂ}
    (hp : p.IsHomogeneous 0) (i : Fin 3) : MvPolynomial.pderiv i p = 0 := by
  have htd : p.totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (σ := Fin 3)).mpr hp
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd]
  exact MvPolynomial.pderiv_C
private theorem polynomialLaplacian_low_degree {p : MvPolynomial (Fin 3) ℂ} {ℓ : ℕ}
    (hp : p.IsHomogeneous ℓ) (hℓ : ℓ ≤ 1) : polynomialLaplacian p = 0 := by
  change (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) = 0
  apply Finset.sum_eq_zero
  intro i hi
  apply homogeneous_zero_pderiv
  simpa only [Nat.sub_eq_zero_of_le hℓ] using hp.pderiv (i := i)
private theorem harmonicPolynomials_low_degree {ℓ : ℕ} (hℓ : ℓ ≤ 1) :
    harmonicPolynomials ℓ = MvPolynomial.homogeneousSubmodule (Fin 3) ℂ ℓ := by
  apply le_antisymm inf_le_left
  intro p hp
  exact ⟨hp, polynomialLaplacian_low_degree hp hℓ⟩
private theorem harmonicPolynomials_finrank_zero : Module.finrank ℂ (harmonicPolynomials 0) = 1 := by
  rw [harmonicPolynomials_low_degree (by omega), homogeneousSphere_finrank]
  simp [Nat.multichoose]
private theorem harmonicPolynomials_finrank_one : Module.finrank ℂ (harmonicPolynomials 1) = 3 := by
  rw [harmonicPolynomials_low_degree (by omega), homogeneousSphere_finrank]
  simp [Nat.multichoose]
private theorem harmonic_dimension_of_laplacian_surjective (ℓ : ℕ)
    (h : Function.Surjective (homogeneousLaplacian ℓ)) :
    Module.finrank ℂ (harmonicPolynomials (ℓ + 2)) = 2 * (ℓ + 2) + 1 := by
  have hh := harmonic_finrank_of_laplacian_surjective ℓ h
  have hm : Nat.multichoose 3 (ℓ + 2) = Nat.multichoose 3 ℓ + (2 * (ℓ + 2) + 1) := by
    have h1 := Nat.multichoose_succ_succ 2 (ℓ + 1)
    have h2 := Nat.multichoose_succ_succ 2 ℓ
    simp only [Nat.multichoose_two] at h1 h2
    change Nat.multichoose 3 (ℓ + 2) = (ℓ + 1 + 1 + 1) + Nat.multichoose 3 (ℓ + 1) at h1
    change Nat.multichoose 3 (ℓ + 1) = (ℓ + 1 + 1) + Nat.multichoose 3 ℓ at h2
    omega
  omega

private theorem homogeneousLaplacian_surjective (n : ℕ) :
    Function.Surjective (homogeneousLaplacian n) := by
  classical
  intro p
  obtain ⟨h, hh, he⟩ := homogeneous_fischer p.property
  let c (k : ℕ) : ℂ :=
    2 * ((k + 1 : ℕ) : ℂ) *
      (2 * ((n - 2 * k : ℕ) : ℂ) + 2 * ((k + 1 : ℕ) : ℂ) + 1)
  let g (k : ℕ) : MvPolynomial (Fin 3) ℂ := (c k)⁻¹ • h k
  let r : MvPolynomial (Fin 3) ℂ :=
    ∑ k ∈ Finset.range (n / 2 + 1), radiusQuadratic ^ (k + 1) * g k
  have hg (k : ℕ) (hk : k ≤ n / 2) :
      g k ∈ harmonicPolynomials (n - 2 * k) :=
    (harmonicPolynomials _).smul_mem _ (hh k hk)
  have hradius : radiusQuadratic.IsHomogeneous 2 := by
    apply MvPolynomial.IsHomogeneous.sum
    intro i hi
    exact MvPolynomial.isHomogeneous_X_pow i 2
  have hr : r.IsHomogeneous (n + 2) := by
    apply MvPolynomial.IsHomogeneous.sum
    intro k hk
    have hk' : k < n / 2 + 1 := Finset.mem_range.mp hk
    have hs := (hradius.pow (k + 1)).mul (hg k (by omega)).1
    convert hs using 1 <;> omega
  refine ⟨⟨r, hr⟩, ?_⟩
  apply Subtype.ext
  change polynomialLaplacian r = p.val
  dsimp [r]
  rw [map_sum, he]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < n / 2 + 1 := Finset.mem_range.mp hk
  have hzero : polynomialLaplacian (g k) = 0 := (hg k (by omega)).2
  have hc : c k ≠ 0 := by
    dsimp [c]
    norm_cast
  rw [laplacian_radius_pow (hg k (by omega)).1, hzero]
  change _ + c k • (radiusQuadratic ^ (k + 1 - 1) *
    ((c k)⁻¹ • h k)) = _
  simp only [mul_zero, zero_add, Nat.add_sub_cancel, mul_smul_comm,
    smul_smul, mul_inv_cancel₀ hc, one_smul]

private theorem finrank_harmonicPolynomials (ℓ : ℕ) :
    Module.finrank ℂ (harmonicPolynomials ℓ) = 2 * ℓ + 1 := by
  rcases ℓ with _ | _ | ℓ
  · simpa using harmonicPolynomials_finrank_zero
  · simpa using harmonicPolynomials_finrank_one
  · exact harmonic_dimension_of_laplacian_surjective ℓ (homogeneousLaplacian_surjective ℓ)

abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := {x : Ambient // x ∈ Metric.sphere 0 1}

noncomputable def hopfVector (k : ComplexSU2) : Ambient :=
  WithLp.toLp 2 (fun i => (compactSphereCoordinate k i).re)

theorem hopfVector_norm (k : ComplexSU2) : ‖hopfVector k‖ = 1 := by
  let m : Matrix (Fin 2) (Fin 2) ℂ := k
  have hu : m * star m = 1 := Matrix.mem_unitaryGroup_iff.mp
    (Matrix.specialUnitaryGroup_le_unitaryGroup k.property)
  have hr := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 1 1).re) hu
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Matrix.one_apply_eq] at hr
  simp only [Complex.star_def, Complex.mul_conj', Complex.add_re, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.one_re] at hr
  have hprod : (m 1 0 * star (m 1 1)).re ^ 2 +
      (m 1 0 * star (m 1 1)).im ^ 2 = ‖m 1 0‖ ^ 2 * ‖m 1 1‖ ^ 2 := by
    calc
      _ = Complex.normSq (m 1 0 * star (m 1 1)) := by
        simp only [Complex.normSq_apply, sq]
      _ = _ := by rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, norm_star]
  have hs : ‖hopfVector k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hopfVector, compactSphereCoordinate, Fin.sum_univ_three,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Complex.ofReal_re, Real.norm_eq_abs, sq_abs,
      ← Complex.ofReal_pow, Complex.sub_re]
    change (2 * (m 1 0 * star (m 1 1)).re) ^ 2 +
      (2 * (m 1 0 * star (m 1 1)).im) ^ 2 +
      (‖m 1 0‖ ^ 2 - ‖m 1 1‖ ^ 2) ^ 2 = 1
    nlinarith [hprod, sq_nonneg (‖m 1 0‖ ^ 2 + ‖m 1 1‖ ^ 2 - 1)]
  nlinarith [norm_nonneg (hopfVector k)]

noncomputable def hopf (k : ComplexSU2) : Sphere :=
  ⟨hopfVector k, by simpa only [Metric.mem_sphere, dist_zero_right] using hopfVector_norm k⟩

def rowSU2 (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : ComplexSU2 :=
  ⟨!![star b, -star a; a, b], by
    have h' : ‖b‖ ^ 2 + ‖a‖ ^ 2 = 1 := by linarith
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
          Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_add, h, h', mul_comm]
    · simp [Matrix.det_fin_two, Complex.star_def, Complex.mul_conj',
        mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_add, h, h']⟩

private theorem hopf_surjective : Function.Surjective hopf := by
  intro x
  have hs : (x : Ambient) 0 ^ 2 + (x : Ambient) 1 ^ 2 + (x : Ambient) 2 ^ 2 = 1 := by
    have hx : ‖(x : Ambient)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using x.property
    have := congrArg (fun r : ℝ => r ^ 2) hx
    simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs,
      sq_abs, one_pow] using this
  have hz : (x : Ambient) 2 ≤ 1 := by
    nlinarith [sq_nonneg ((x : Ambient) 0), sq_nonneg ((x : Ambient) 1)]
  by_cases he : (x : Ambient) 2 = 1
  · have h0 : (x : Ambient) 0 = 0 := by nlinarith [sq_nonneg ((x : Ambient) 1)]
    have h1 : (x : Ambient) 1 = 0 := by nlinarith [sq_nonneg ((x : Ambient) 0)]
    refine ⟨rowSU2 1 0 (by simp), ?_⟩
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [hopf, hopfVector, compactSphereCoordinate, rowSU2, h0, h1, he]
  · let r : ℝ := Real.sqrt ((1 - (x : Ambient) 2) / 2)
    have hr : 0 < r := Real.sqrt_pos.2 (by have hz' : (x : Ambient) 2 < 1 := lt_of_le_of_ne hz he; linarith)
    have hr2 : r ^ 2 = (1 - (x : Ambient) 2) / 2 :=
      Real.sq_sqrt (by linarith)
    let a : ℂ := ⟨(x : Ambient) 0 / (2*r), (x : Ambient) 1 / (2*r)⟩
    let b : ℂ := r
    have ha : ‖a‖ ^ 2 = (1 + (x : Ambient) 2) / 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp [a]
      field_simp
      nlinarith [hr2]
    have hb : ‖b‖ ^ 2 = (1 - (x : Ambient) 2) / 2 := by
      simpa [b, Complex.norm_real, sq_abs] using hr2
    refine ⟨rowSU2 a b (by rw [ha, hb]; ring), ?_⟩
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [hopf, hopfVector, compactSphereCoordinate, rowSU2,
      ha, hb, a, b, Complex.mul_re, Complex.mul_im, ne_of_gt hr,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div, hr2]
    all_goals field_simp
    all_goals ring

noncomputable def polynomialSphere (p : MvPolynomial (Fin 3) ℂ) (x : Sphere) : ℂ :=
  MvPolynomial.eval (fun i => ((x : Ambient) i : ℂ)) p

private theorem homogeneous_eval_scale {p : MvPolynomial (Fin 3) ℂ} {ℓ : ℕ}
    (hp : p.IsHomogeneous ℓ) (t : ℂ) (x : Fin 3 → ℂ) :
    MvPolynomial.eval (fun i => t * x i) p = t ^ ℓ * MvPolynomial.eval x p := by
  classical
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : ∑ i : Fin 3, d i = ℓ := by
    have hh := hp (MvPolynomial.mem_support_iff.mp hd)
    change Finsupp.weight (fun _ : Fin 3 => (1 : ℕ)) d = ℓ at hh
    rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at hh
    exact hh
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, hdeg]
  ring
private theorem homogeneous_sphere_eq_zero {p : MvPolynomial (Fin 3) ℂ} {ℓ : ℕ}
    (hp : p.IsHomogeneous ℓ) (h : ∀ x : Sphere, polynomialSphere p x = 0) : p = 0 := by
  apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
    (fun _ => by simpa using Set.infinite_univ.image Complex.ofReal_injective.injOn)
  intro z hz
  have hreal : ∀ i : Fin 3, ∃ r : ℝ, (r : ℂ) = z i := fun i => hz i (Set.mem_univ _)
  choose r hr using hreal
  let x : Ambient := WithLp.toLp 2 r
  have eval_real (y : Ambient) (hy : y ≠ 0) :
      MvPolynomial.eval (fun i => (y i : ℂ)) p = 0 := by
    let u : Sphere := ⟨‖y‖⁻¹ • y, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩
    have hu := h u
    change MvPolynomial.eval (fun i => ((u : Ambient) i : ℂ)) p = 0 at hu
    have hs := homogeneous_eval_scale hp (‖y‖ : ℂ) (fun i => ((u : Ambient) i : ℂ))
    have he : (fun i => (‖y‖ : ℂ) * ((u : Ambient) i : ℂ)) = (fun i => (y i : ℂ)) := by
      funext i
      change (‖y‖ : ℂ) * ((‖y‖⁻¹ * y i : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_mul]
    rw [he] at hs
    simpa only [polynomialSphere] using hs.trans (by rw [hu]; simp)
  have hx : x ≠ 0 ∨ x = 0 := ne_or_eq x 0
  rcases hx with hx | hx
  · have hh := eval_real x hx
    simpa only [x, hr, PiLp.toLp_apply, map_zero] using hh
  · have he : MvPolynomial.eval (fun i => (x i : ℂ)) p = 0 := by
      by_cases hℓ : ℓ = 0
      · subst ℓ
        have htd : p.totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (σ := Fin 3)).mpr hp
        have hc : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
        rw [hc]
        have hs := h (⟨WithLp.toLp 2 ![1,0,0], by simp [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_succ]⟩ : Sphere)
        rw [hc] at hs
        simpa only [polynomialSphere, MvPolynomial.eval_C] using hs
      · have hs := homogeneous_eval_scale hp 0 (fun _ => 0)
        simp [hℓ] at hs
        simpa [hx] using hs
    simpa only [x, hr, PiLp.toLp_apply, map_zero] using he

private theorem harmonicSphere_injective (ℓ : ℕ) :
    Function.Injective (fun p : harmonicPolynomials ℓ => polynomialSphere p.val) := by
  intro p q hpq
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply homogeneous_sphere_eq_zero (p.property.1.sub q.property.1)
  intro x
  simpa [polynomialSphere, map_sub] using sub_eq_zero.mpr (congrFun hpq x)

end CompactDimension

theorem polynomialCompactHarmonics_finrank (ℓ : ℕ) :
    Module.finrank ℂ ((harmonicPolynomials ℓ).map polynomialCompactRestriction) =
      2 * ℓ + 1 := by
  let f : harmonicPolynomials ℓ →ₗ[ℂ]
      ((harmonicPolynomials ℓ).map polynomialCompactRestriction) :=
    (polynomialCompactRestriction.domRestrict (harmonicPolynomials ℓ)).codRestrict _
      (fun p => Submodule.mem_map.mpr ⟨p, p.property, rfl⟩)
  have hinj : Function.Injective f := by
    intro p q hpq
    apply CompactDimension.harmonicSphere_injective ℓ
    funext x
    obtain ⟨k, hk⟩ := CompactDimension.hopf_surjective x
    have h := congrFun (congrArg Subtype.val hpq) k
    have hc : (fun i => (((CompactDimension.hopf k : CompactDimension.Ambient) i) : ℂ)) =
        compactSphereCoordinate k := by
      funext i
      fin_cases i <;> simp [CompactDimension.hopf, CompactDimension.hopfVector,
        compactSphereCoordinate, ← Complex.ofReal_pow]
    change MvPolynomial.eval (fun i => ((x : CompactDimension.Ambient) i : ℂ)) p.val =
      MvPolynomial.eval (fun i => ((x : CompactDimension.Ambient) i : ℂ)) q.val
    rw [← hk, hc]
    exact h
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨p, hp, he⟩ := Submodule.mem_map.mp y.property
    refine ⟨⟨p, hp⟩, ?_⟩
    exact Subtype.ext he
  exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq.symm.trans
    (CompactDimension.finrank_harmonicPolynomials ℓ)

end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.PGLComplex.BruhatHopfCoordinates
section







namespace DedekindZetaZeroFree.ComplexLocal.StereographicTransport
open MeasureTheory
open ComplexFractionalInverse.RawSphereProjection
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxHarmonicIntertwinerSpectrum
open scoped RealInnerProductSpace

noncomputable def radius (z : ℂ) : ℝ := Real.sqrt (denominator z)

theorem radius_pos (z : ℂ) : 0 < radius z := by
  apply Real.sqrt_pos.mpr
  unfold denominator
  positivity

theorem radius_sq (z : ℂ) : radius z ^ 2 = denominator z := by
  apply Real.sq_sqrt
  unfold denominator
  positivity

noncomputable def kappa (z : ℂ) : ComplexSU2 :=
  ⟨!![star z / (radius z : ℂ), -1 / (radius z : ℂ);
      1 / (radius z : ℂ), z / (radius z : ℂ)], by
    have hn : ‖(1 : ℂ) / (radius z : ℂ)‖ ^ 2 +
        ‖z / (radius z : ℂ)‖ ^ 2 = 1 := by
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (radius_pos z), norm_one, div_pow, div_pow, radius_sq]
      unfold denominator
      field_simp
    have hm : !![star z / (radius z : ℂ), -1 / (radius z : ℂ);
        1 / (radius z : ℂ), z / (radius z : ℂ)] =
        !![star (z / (radius z : ℂ)), -star (1 / (radius z : ℂ));
        1 / (radius z : ℂ), z / (radius z : ℂ)] := by
      simp [star_div₀, neg_div]
    rw [hm]
    generalize ha : (1 : ℂ) / (radius z : ℂ) = a at *
    generalize hb : z / (radius z : ℂ) = b at *
    have hn' : ‖b‖ ^ 2 + ‖a‖ ^ 2 = 1 := by linarith
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
          Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_add, hn, hn', mul_comm]
    · simp [Matrix.det_fin_two, Complex.star_def, Complex.mul_conj',
        mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_add, hn, hn']⟩

noncomputable def unsignedUpper (z : ℂ) : ComplexGL2 :=
  upperTriangular (Units.mk0 (-1 / (radius z : ℂ)) (by
    exact div_ne_zero (by simp) (Complex.ofReal_ne_zero.mpr (radius_pos z).ne')))
    (Units.mk0 (radius z : ℂ) (Complex.ofReal_ne_zero.mpr (radius_pos z).ne'))
    (star z / (radius z : ℂ))

theorem normalized_bruhat_factorization (z : ℂ) :
    weyl * upperUnipotent z = unsignedUpper z * complexSU2Embedding (kappa z) ∧
      (∀ (f : PrincipalSeries positiveParameter) (k : ComplexSU2),
        f (weyl * upperUnipotent z * complexSU2Embedding k) =
          ((denominator z ^ (-(4 / 3) : ℝ) : ℝ) : ℂ) *
            compactRestriction positiveParameter f (kappa z * k)) := by
  have hr : (radius z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (radius_pos z).ne'
  have hs : (radius z : ℂ)^2 = 1 + z * star z := by
    rw [← Complex.ofReal_pow, radius_sq, denominator, Complex.star_def,
      Complex.mul_conj', ← Complex.ofReal_pow]
    simp
  have hfac : weyl * upperUnipotent z = unsignedUpper z * complexSU2Embedding (kappa z) := by
    apply Units.ext
    change !![(0 : ℂ), 1; 1, 0] * !![(1 : ℂ), z; 0, 1] =
      !![-1 / (radius z : ℂ), star z / (radius z : ℂ); 0, (radius z : ℂ)] *
      !![star z / (radius z : ℂ), -1 / (radius z : ℂ);
        1 / (radius z : ℂ), z / (radius z : ℂ)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp
      ring
    · field_simp
      simpa [Complex.star_def, mul_comm] using hs
    · field_simp
    · field_simp
  refine ⟨hfac, ?_⟩
  intro f k
  rw [hfac, mul_assoc, ← map_mul]
  have hc := f.property.1
  dsimp [HasCovariance] at hc
  rw [unsignedUpper, hc]
  change _ * _ = _ * _
  congr 1
  congr 1
  dsimp [inductionWeight, complexAbs]
  have hn : ‖(-1 / (radius z : ℂ)) / (radius z : ℂ)‖ ^ 2 =
      denominator z ^ (-2 : ℝ) := by
    simp only [norm_div, norm_neg, norm_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (radius_pos z)]
    rw [div_div, ← sq, div_pow, radius_sq, one_pow, Real.rpow_neg (by
      unfold denominator; positivity), Real.rpow_two]
    ring
  rw [hn, ← Real.rpow_mul (by unfold denominator; positivity)]
  congr 1
  norm_num [positiveParameter]

def HasRawHopfCoordinates (H : ComplexSU2 → rawSphere) : Prop :=
  ∀ k, (H k : rawAmbient) =
    WithLp.toLp 2 (fun i => (compactSphereCoordinate k i).re)

private theorem su2_entries (k : ComplexSU2) : (k : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = star ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ∧
  (k : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -star ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  let m : Matrix (Fin 2) (Fin 2) ℂ := k
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup k.property)
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2
  have ha : star m = Matrix.adjugate m := by
    calc
      star m = 1 * star m := by simp
      _ = (Matrix.adjugate m * m) * star m := by rw [Matrix.adjugate_mul, hd]; simp
      _ = Matrix.adjugate m * (m * star m) := by rw [mul_assoc]
      _ = Matrix.adjugate m := by rw [hu]; simp
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) ha
  have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 0) ha
  simp only [Matrix.star_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h10
  constructor
  · simpa using congrArg star h00
  · simpa using congrArg star h10

private theorem su2_row_norm (k : ComplexSU2) :
    ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re ^ 2 +
    ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0).im ^ 2 +
    ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re ^ 2 +
    ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1).im ^ 2 = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup k.property)
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 1 1).re) hu
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Complex.mul_re, Complex.star_def, Complex.normSq_apply] at h
  nlinarith

noncomputable def hopfLinear (a b : ℂ) : rawAmbient →ₗ[ℝ] rawAmbient where
  toFun x := WithLp.toLp 2 ![
    (b.re^2-b.im^2-a.re^2+a.im^2)*x 0 + (2*b.re*b.im-2*a.re*a.im)*x 1 +
      (-2*a.re*b.re-2*a.im*b.im)*x 2,
    (-2*b.re*b.im-2*a.re*a.im)*x 0 + (b.re^2-b.im^2+a.re^2-a.im^2)*x 1 +
      (-2*a.im*b.re+2*a.re*b.im)*x 2,
    (2*a.re*b.re-2*a.im*b.im)*x 0 + (2*a.re*b.im+2*a.im*b.re)*x 1 +
      (b.re^2+b.im^2-a.re^2-a.im^2)*x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

private theorem hopfLinear_norm (a b : ℂ)
    (h : a.re^2+a.im^2+b.re^2+b.im^2 = 1) (x : rawAmbient) :
    ‖hopfLinear a b x‖ = ‖x‖ := by
  have hs : ‖hopfLinear a b x‖^2 = ‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three, hopfLinear, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one]
    calc
      _ = (a.re^2+a.im^2+b.re^2+b.im^2)^2 * (x 0^2+x 1^2+x 2^2) := by ring
      _ = _ := by rw [h]; ring
  nlinarith [norm_nonneg x, norm_nonneg (hopfLinear a b x)]

private theorem hopfLinear_action (H : ComplexSU2 → rawSphere)
    (hH : HasRawHopfCoordinates H) (l k : ComplexSU2) :
    (H (l * k) : rawAmbient) = hopfLinear
      ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
      ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1) (H l) := by
  rw [hH, hH]
  obtain ⟨h0, h1⟩ := su2_entries k
  ext i
  fin_cases i <;>
    simp [compactSphereCoordinate, hopfLinear, Matrix.mul_apply, Fin.sum_univ_two,
      h0, h1, Complex.mul_re, Complex.mul_im, Complex.star_def,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;> ring

private theorem hopf_kappa (H : ComplexSU2 → rawSphere)
    (hH : HasRawHopfCoordinates H) (z : ℂ) : H (kappa z) = sigma z := by
  apply Subtype.ext
  rw [hH]
  have hr : radius z ≠ 0 := (radius_pos z).ne'
  ext i
  fin_cases i <;>
    simp [compactSphereCoordinate, kappa, sigma, sigmaVector, Complex.star_def,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
      Complex.normSq_apply, ← Complex.normSq_eq_norm_sq]
  · rw [← radius_sq]
    field_simp
  · rw [← radius_sq]
    field_simp
  · simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
      zero_pow (by decide : 2 ≠ 0), add_zero, ← Complex.ofReal_div,
      ← Complex.ofReal_pow, Complex.ofReal_re, abs_of_pos (radius_pos z)]
    have hn := Complex.normSq_eq_norm_sq z
    simp [Complex.normSq_apply] at hn
    rw [div_pow, ← hn, ← radius_sq]
    field_simp
    ring

theorem hopf_rotation_geometry (H : ComplexSU2 → rawSphere)
    (hH : HasRawHopfCoordinates H) :
    (∀ z : ℂ, H (kappa z) = sigma z) ∧
      (∀ k : ComplexSU2, ∃ R : rawAmbient ≃ₗᵢ[ℝ] rawAmbient,
        (∀ l : ComplexSU2, H (l * k) = rotation R (H l)) ∧
        (∀ z : ℂ, (1 - inner ℝ (H k : rawAmbient)
          (H (kappa z * k) : rawAmbient)) / 2 = 1 / denominator z)) := by
  refine ⟨hopf_kappa H hH, ?_⟩
  intro k
  let L := hopfLinear ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
    ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
  let J : rawAmbient →ₗᵢ[ℝ] rawAmbient :=
    ⟨L, hopfLinear_norm _ _ (su2_row_norm k)⟩
  let R : rawAmbient ≃ₗᵢ[ℝ] rawAmbient := J.toLinearIsometryEquiv rfl
  have ha (l : ComplexSU2) : H (l * k) = rotation R (H l) := by
    apply Subtype.ext
    exact hopfLinear_action H hH l k
  refine ⟨R, ha, ?_⟩
  intro z
  have h1 : (H (1 : ComplexSU2) : rawAmbient) = WithLp.toLp 2 ![0, 0, -1] := by
    rw [hH]
    ext i
    fin_cases i <;> simp [compactSphereCoordinate]
  have hk : H k = rotation R (H 1) := by simpa using ha 1
  rw [hk, ha, hopf_kappa H hH]
  change (1 - inner ℝ (R (H 1 : rawAmbient)) (R (sigma z : rawAmbient))) / 2 = _
  rw [R.inner_map_map, h1]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    sigma, sigmaVector]
  unfold denominator
  field_simp
  ring

theorem positive_section_stereographic (H : ComplexSU2 → rawSphere)
    (hH : HasRawHopfCoordinates H) (f : PrincipalSeries positiveParameter)
    (F : rawSphere → ℂ)
    (hf : ∀ k, compactRestriction positiveParameter f k = F (H k))
    (k : ComplexSU2) :
    MeasurePreserving (fun z => H (kappa z * k)) planeProbability rawSphereArea ∧
      (∀ z : ℂ, f (weyl * upperUnipotent z * complexSU2Embedding k) =
        (3 * Real.pi : ℂ) *
          (denominator z ^ (-2 : ℝ) / Real.pi : ℝ) *
          (((1 / 3 : ℝ) *
            ((1 - inner ℝ (H k : rawAmbient)
              (H (kappa z * k) : rawAmbient)) / 2) ^ (1 / 3 - 1 : ℝ) : ℝ) : ℂ) *
          F (H (kappa z * k))) := by
  obtain ⟨hσ, hg⟩ := hopf_rotation_geometry H hH
  obtain ⟨R, hR, ht⟩ := hg k
  constructor
  · have he : (fun z => H (kappa z * k)) = rotation R ∘ sigma := by
      funext z
      rw [hR, hσ]
      rfl
    rw [he]
    have hmp : MeasurePreserving (rotation R) rawSphereArea rawSphereArea := by
      refine ⟨(rotation_continuous R).measurable, ?_⟩
      rw [rawSphereArea, Measure.map_smul, (rotation_preserving R).map_eq]
      exact (rotation_continuous R).measurable.aemeasurable
    exact hmp.comp stereographic_measure_transport.1
  · intro z
    rw [(normalized_bruhat_factorization z).2 f k, hf, ht]
    have hD : 0 < denominator z := by unfold denominator; positivity
    have hs : denominator z ^ (-(4 / 3) : ℝ) =
        3 * Real.pi * (denominator z ^ (-2 : ℝ) / Real.pi) *
        ((1 / 3 : ℝ) * (1 / denominator z) ^ (1 / 3 - 1 : ℝ)) := by
      rw [show (1 / denominator z) = (denominator z)⁻¹ by simp,
        ← Real.rpow_neg_eq_inv_rpow]
      have he : -(4 / 3 : ℝ) = -2 + -(1 / 3 - 1) := by norm_num
      rw [he, Real.rpow_add hD]
      field_simp
    rw [show (3 * Real.pi : ℂ) *
        (↑(denominator z ^ (-2 : ℝ) / Real.pi) : ℂ) *
        (↑((1 / 3 : ℝ) * (1 / denominator z) ^ (1 / 3 - 1 : ℝ)) : ℂ) =
        ↑(denominator z ^ (-(4 / 3) : ℝ)) by
      exact_mod_cast hs.symm]

end DedekindZetaZeroFree.ComplexLocal.StereographicTransport

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ClosedCellJetsAndEigenDistributions
section






section

namespace DedekindZetaZeroFree.KPCplxClosedCellJets.CutoffAnnihilation

open KPCplxPrincipalSeriesCharts

theorem functional_zero_of_cutoff_approximation
    (s : ℝ) (T : PrincipalSeries s →L[ℂ] ℂ)
    (hT : ∀ g : PrincipalSeries s,
      (∃ ε : ℝ, 0 < ε ∧ ∀ u : ℂ, ‖u‖ < ε → infinityCoordinate g u = 0) → T g = 0)
    (F : Finset ℕ) (C : NNReal)
    (hb : ∀ f : PrincipalSeries s, ‖T f‖ ≤ C * (F.sup (chartSeminorm s)) f)
    (f : PrincipalSeries s)
    (happrox : ∀ δ : ℝ, 0 < δ → ∃ g : PrincipalSeries s,
      (∃ ε : ℝ, 0 < ε ∧ ∀ u : ℂ, ‖u‖ < ε → infinityCoordinate g u = 0) ∧
        (F.sup (chartSeminorm s)) (f - g) < δ) : T f = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := happrox (ε / ((C : ℝ) + 1)) (div_pos hε (by positivity))
  have heq : T f = T (f - g) := by rw [map_sub, hT g hg, sub_zero]
  rw [heq]
  have hb' := hb (f - g)
  have hp := apply_nonneg (F.sup (chartSeminorm s)) (f - g)
  have hmul : (C : ℝ) * (F.sup (chartSeminorm s)) (f - g) ≤ ε := by
    have hh : (F.sup (chartSeminorm s)) (f - g) * ((C : ℝ) + 1) < ε :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < (C : ℝ) + 1)).mp hfg
    nlinarith
  nlinarith [hb'.trans hmul]

end DedekindZetaZeroFree.KPCplxClosedCellJets.CutoffAnnihilation

end

section

namespace DedekindZetaZeroFree.KPCplxClosedCellCutoffApproximation

open KPCplxPrincipalSeriesCharts

theorem seminorm_bound_annihilates_approximable (s : ℝ)
    (T : PrincipalSeries s →L[ℂ] ℂ) (F : Finset ℕ) (C : NNReal)
    (hC : C ≠ 0)
    (hbound : ∀ f : PrincipalSeries s, ‖T f‖ ≤ C * (F.sup (chartSeminorm s)) f)
    (hsupport : ∀ g : PrincipalSeries s,
      (∃ δ : ℝ, 0 < δ ∧ ∀ u : ℂ, ‖u‖ < δ → infinityCoordinate g u = 0) → T g = 0)
    (f : PrincipalSeries s)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ g : PrincipalSeries s,
      (∃ δ : ℝ, 0 < δ ∧ ∀ u : ℂ, ‖u‖ < δ → infinityCoordinate g u = 0) ∧
      (F.sup (chartSeminorm s)) (f - g) < ε) :
    T f = 0 := by
  exact KPCplxClosedCellJets.CutoffAnnihilation.functional_zero_of_cutoff_approximation
    s T hsupport F C hbound f happrox

end DedekindZetaZeroFree.KPCplxClosedCellCutoffApproximation

end

section

namespace DedekindZetaZeroFree.KPCplxClosedCellJets

open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar

def SupportedAwayInfinity (s : ℝ) (f : PrincipalSeries s) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℂ, ‖u‖ < ε → infinityCoordinate f u = 0

def SupportedAtInfinity (s : ℝ) (T : PrincipalSeries s →L[ℂ] ℂ) : Prop :=
  ∀ f : PrincipalSeries s, SupportedAwayInfinity s f → T f = 0

def IsEigenDistribution (s : ℝ) (ψ : AddChar ℂ Circle)
    (T : PrincipalSeries s →L[ℂ] ℂ) : Prop :=
  ∀ (t : ℂ) (f : PrincipalSeries s),
    T (KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f) = (ψ t : ℂ) * T f

abbrev JetData (n : ℕ) := (k : Fin (n + 1)) → (Fin k.val → Fin 2) → ℂ

noncomputable def jetAtInfinity (s : ℝ) (n : ℕ) (f : PrincipalSeries s) : JetData n :=
  fun k v => iteratedFDeriv ℝ k.val (infinityCoordinate f) 0
    (fun i => if v i = 0 then (1 : ℂ) else Complex.I)

noncomputable def jetSubspace (s : ℝ) (n : ℕ) : Submodule ℂ (JetData n) :=
  Submodule.span ℂ (Set.range (jetAtInfinity s n))

abbrev JetSpace (s : ℝ) (n : ℕ) := ↥(jetSubspace s n)

noncomputable def sectionJet (s : ℝ) (n : ℕ) (f : PrincipalSeries s) : JetSpace s n :=
  ⟨jetAtInfinity s n f, Submodule.subset_span (Set.mem_range_self f)⟩

def IsJetAction (s : ℝ) (n : ℕ) (ρ : ℂ → Module.End ℂ (JetSpace s n)) : Prop :=
  ∀ (t : ℂ) (f : PrincipalSeries s),
    ρ t (sectionJet s n f) =
      sectionJet s n (KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f)

theorem jetAtInfinity_add (s : ℝ) (n : ℕ) (f g : PrincipalSeries s) :
    jetAtInfinity s n (f + g) = jetAtInfinity s n f + jetAtInfinity s n g := by
  funext k v
  simp only [jetAtInfinity, Pi.add_apply]
  have h : infinityCoordinate ((f + g : PrincipalSeries s) : ComplexGL2 → ℂ) =
      infinityCoordinate (f : ComplexGL2 → ℂ) + infinityCoordinate (g : ComplexGL2 → ℂ) := by
    funext u
    rfl
  rw [h, iteratedFDeriv_add_apply]
  · rfl
  · exact ((f.2.2.2).of_le (by simp)).contDiffAt
  · exact ((g.2.2.2).of_le (by simp)).contDiffAt

theorem jetAtInfinity_smul (s : ℝ) (n : ℕ) (c : ℂ) (f : PrincipalSeries s) :
    jetAtInfinity s n (c • f) = c • jetAtInfinity s n f := by
  funext k v
  simp only [jetAtInfinity, Pi.smul_apply]
  have h : infinityCoordinate ((c • f : PrincipalSeries s) : ComplexGL2 → ℂ) =
      c • infinityCoordinate (f : ComplexGL2 → ℂ) := by
    funext u
    rfl
  rw [h, iteratedFDeriv_const_smul_apply]
  · rfl
  · exact ((f.2.2.2).of_le (by simp)).contDiffAt

noncomputable def jetLinear (s : ℝ) (n : ℕ) : PrincipalSeries s →ₗ[ℂ] JetData n where
  toFun := jetAtInfinity s n
  map_add' := jetAtInfinity_add s n
  map_smul' := jetAtInfinity_smul s n

theorem sectionJet_surjective (s : ℝ) (n : ℕ) :
    Function.Surjective (sectionJet s n) := by
  intro j
  have hle : jetSubspace s n ≤ LinearMap.range (jetLinear s n) := by
    rw [jetSubspace]
    apply Submodule.span_le.mpr
    rintro y ⟨f, rfl⟩
    exact ⟨f, rfl⟩
  obtain ⟨f, hf⟩ := hle j.2
  exact ⟨f, Subtype.ext hf⟩

theorem distribution_finite_seminorm_bound (s : ℝ) (T : PrincipalSeries s →L[ℂ] ℂ) :
    ∃ (F : Finset ℕ) (C : NNReal), C ≠ 0 ∧
      ∀ f : PrincipalSeries s, ‖T f‖ ≤ C * (F.sup (chartSeminorm s)) f := by
  obtain ⟨F, C, hC, hbound⟩ :=
    Seminorm.bound_of_continuous (⟨rfl⟩ : WithSeminorms (chartSeminorm s))
      ((normSeminorm ℂ ℂ).comp T.toLinearMap) (continuous_norm.comp T.continuous)
  refine ⟨F, C, hC, ?_⟩
  intro f
  simpa [Seminorm.comp_apply, coe_normSeminorm, NNReal.smul_def, smul_eq_mul] using hbound f

theorem jetAtInfinity_eq_zero_iff (s : ℝ) (n : ℕ) (f : PrincipalSeries s) :
    jetAtInfinity s n f = 0 ↔ ∀ k ≤ n, iteratedFDeriv ℝ k (infinityCoordinate f) 0 = 0 := by
  constructor
  · intro h k hk
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply (Module.Basis.ext_multilinear (fun _ : Fin k => Complex.basisOneI))
    intro v
    have hv := congrArg (fun j : JetData n => j ⟨k, by omega⟩ v) h
    change iteratedFDeriv ℝ k (infinityCoordinate f) 0
      (fun i => if v i = 0 then (1 : ℂ) else Complex.I) = 0 at hv
    change iteratedFDeriv ℝ k (infinityCoordinate f) 0 (fun i => Complex.basisOneI (v i)) = 0
    have hb : (fun i => Complex.basisOneI (v i)) =
        (fun i => if v i = 0 then (1 : ℂ) else Complex.I) := by
      funext i
      rw [Complex.coe_basisOneI]
      generalize hv : v i = a
      fin_cases a <;> simp
    rw [hb]
    exact hv
  · intro h
    funext k v
    simp only [jetAtInfinity, h k.val (by omega), ContinuousMultilinearMap.zero_apply,
      Pi.zero_apply]

noncomputable def sectionJetLinear (s : ℝ) (n : ℕ) :
    PrincipalSeries s →ₗ[ℂ] JetSpace s n where
  toFun := sectionJet s n
  map_add' := by
    intro f g
    apply Subtype.ext
    exact jetAtInfinity_add s n f g
  map_smul' := by
    intro c f
    apply Subtype.ext
    exact jetAtInfinity_smul s n c f

theorem factors_jet_iff_annihilates_kernel (s : ℝ) (n : ℕ)
    (T : PrincipalSeries s →L[ℂ] ℂ) :
    (∃ L : JetSpace s n →ₗ[ℂ] ℂ, ∀ f, T f = L (sectionJet s n f)) ↔
      ∀ f : PrincipalSeries s, jetAtInfinity s n f = 0 → T f = 0 := by
  constructor
  · rintro ⟨L, hL⟩ f hf
    rw [hL f]
    have hj : sectionJet s n f = 0 := Subtype.ext hf
    rw [hj, map_zero]
  · intro h
    let J := sectionJetLinear s n
    have hker : J.ker ≤ T.toLinearMap.ker := by
      intro f hf
      apply h f
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hf)
    have hsurj : Function.Surjective J := sectionJet_surjective s n
    let e := J.quotKerEquivOfSurjective hsurj
    refine ⟨(J.ker.liftQ T.toLinearMap hker).comp e.symm.toLinearMap, ?_⟩
    intro f
    change T f = J.ker.liftQ T.toLinearMap hker (e.symm (J f))
    dsimp only [e]
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl

theorem factors_finite_jet_iff (s : ℝ) (T : PrincipalSeries s →L[ℂ] ℂ) :
    (∃ n : ℕ, ∃ L : JetSpace s n →ₗ[ℂ] ℂ,
      ∀ f : PrincipalSeries s, T f = L (sectionJet s n f)) ↔
    ∃ n : ℕ, ∀ f : PrincipalSeries s, jetAtInfinity s n f = 0 → T f = 0 := by
  exact exists_congr (fun n => factors_jet_iff_annihilates_kernel s n T)

theorem supportedAtInfinity_factors_finite_jet (s : ℝ)
    (T : PrincipalSeries s →L[ℂ] ℂ) (hT : SupportedAtInfinity s T) :
    ∃ n : ℕ, ∃ L : JetSpace s n →ₗ[ℂ] ℂ,
      ∀ f : PrincipalSeries s, T f = L (sectionJet s n f) := by

  apply (factors_finite_jet_iff s T).mpr
  obtain ⟨F, C, hC, hbound⟩ := distribution_finite_seminorm_bound s T
  obtain ⟨n, hn⟩ := KPCplxClosedCellCutoffApproximation.finite_seminorm_cutoff_approximation s F
  refine ⟨n, ?_⟩
  intro f hf
  have hflat := (jetAtInfinity_eq_zero_iff s n f).mp hf
  exact KPCplxClosedCellCutoffApproximation.seminorm_bound_annihilates_approximable
    s T F C hC hbound hT f (hn f hflat)

private theorem upperTriangular_one_one (t : ℂ) :
    upperTriangular 1 1 t = upperUnipotent t := by
  apply Matrix.GeneralLinearGroup.ext
  simp [upperTriangular, upperUnipotent]

private theorem lowerUnipotent_zero : lowerUnipotent 0 = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  simp [lowerUnipotent]

private theorem inductionWeight_one_one (s : ℝ) : inductionWeight s 1 1 = 1 := by
  simp [inductionWeight, complexAbs]

theorem infinityCoordinate_zero_unipotent_fixed (s : ℝ) (t : ℂ) (f : PrincipalSeries s) :
    infinityCoordinate (KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f) 0 =
      infinityCoordinate f 0 := by
  rw [pi_mk]
  change f (lowerUnipotent 0 * upperUnipotent t) = f (lowerUnipotent 0)
  rw [lowerUnipotent_zero, one_mul, ← upperTriangular_one_one]
  conv_lhs => rw [← mul_one (upperTriangular (1 : ℂˣ) 1 t)]
  rw [f.2.1 1 1 t 1]
  simp [inductionWeight_one_one]

private theorem closedCell_matrix_factor (u t : ℂ) (h : 1 + u * t ≠ 0) :
    lowerUnipotent u * upperUnipotent t =
      upperTriangular (Units.mk0 (1 + u * t) h)⁻¹ (Units.mk0 (1 + u * t) h) t *
        lowerUnipotent (u / (1 + u * t)) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerUnipotent, upperUnipotent, upperTriangular, Matrix.mul_apply,
      Fin.sum_univ_two]
  <;> field_simp
  <;> ring

theorem infinityCoordinate_unipotent_formula (s : ℝ) (u t : ℂ) (h : 1 + u * t ≠ 0) (f : PrincipalSeries s) :
    infinityCoordinate (KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f) u =
      (inductionWeight s (Units.mk0 (1 + u * t) h)⁻¹
        (Units.mk0 (1 + u * t) h) : ℂ) * infinityCoordinate f (u / (1 + u * t)) := by
  rw [pi_mk]
  change f (lowerUnipotent u * upperUnipotent t) = _
  rw [closedCell_matrix_factor u t h, f.2.1]
  rfl

noncomputable def weight (s : ℝ) (t u : ℂ) : ℂ :=
  Real.rpow (Complex.normSq ((1 + u * t)⁻¹ / (1 + u * t))) (1 / 2 + s)
private theorem weight_eq (s : ℝ) (u t : ℂ) (h : 1 + u * t ≠ 0) :
    (inductionWeight s (Units.mk0 (1 + u * t) h)⁻¹
        (Units.mk0 (1 + u * t) h) : ℂ) = weight s t u := by
  simp [inductionWeight, complexAbs, weight, Complex.normSq_eq_norm_sq, div_pow]
private theorem weight_diff (s : ℝ) (t : ℂ) :
    DifferentiableAt ℝ (weight s t) 0 := by
  unfold weight
  have h : DifferentiableAt ℝ (fun u : ℂ =>
      Real.rpow (Complex.normSq ((1 + u * t)⁻¹ / (1 + u * t))) (1 / 2 + s)) 0 := by
    apply DifferentiableAt.rpow_const
    · have hd : DifferentiableAt ℝ (fun x : ℂ => (1 + x * t)⁻¹ / (1 + x * t)) 0 := by
        have ha : DifferentiableAt ℂ (fun x : ℂ => 1 + x * t) 0 := by fun_prop
        exact ((ha.inv (by simp)).div ha (by simp)).restrictScalars ℝ
      have hr := Complex.reCLM.differentiableAt.comp 0 hd
      have hi := Complex.imCLM.differentiableAt.comp 0 hd
      exact (hr.mul hr).add (hi.mul hi)
    · simp
  exact Complex.ofRealCLM.differentiableAt.comp 0 h
private theorem coord_deriv (t : ℂ) : HasFDerivAt (fun u : ℂ => u / (1 + u * t))
    (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have h : HasDerivAt (fun u : ℂ => u / (1 + u * t)) 1 0 := by
    convert (hasDerivAt_id (0 : ℂ)).div
      ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add ((hasDerivAt_id (0 : ℂ)).mul_const t))
      (by simp) using 1 <;> simp [Pi.div_def, Pi.add_def]
  convert h.hasFDerivAt.restrictScalars ℝ using 1
  ext u
  simp

private theorem weight_zero (s : ℝ) (t : ℂ) : weight s t 0 = 1 := by
  simp [weight]
private theorem coord_formula_eventually (s : ℝ) (t : ℂ) (f : PrincipalSeries s) :
    infinityCoordinate (KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f) =ᶠ[nhds 0]
      fun u => weight s t u * infinityCoordinate f (u / (1 + u * t)) := by
  have h : ∀ᶠ u : ℂ in nhds 0, 1 + u * t ≠ 0 :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually_ne
      (by simp : (1 : ℂ) + 0 * t ≠ 0)
  filter_upwards [h] with u hu
  rw [infinityCoordinate_unipotent_formula s u t hu f, weight_eq]

theorem infinityCoordinate_fderiv_unipotent_fixed_of_zero (s : ℝ) (t : ℂ) (f : PrincipalSeries s) (hf : infinityCoordinate f 0 = 0) :
    fderiv ℝ (infinityCoordinate (KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f)) 0 =
      fderiv ℝ (infinityCoordinate f) 0 := by
  have hF : DifferentiableAt ℝ (infinityCoordinate f) 0 :=
    f.2.2.2.differentiable (by simp) 0
  have hg : HasFDerivAt (fun u => infinityCoordinate f (u / (1 + u * t)))
      (fderiv ℝ (infinityCoordinate f) 0) 0 := by
    have ho : HasFDerivAt (infinityCoordinate f) (fderiv ℝ (infinityCoordinate f) 0)
        ((fun u : ℂ => u / (1 + u * t)) 0) := by simpa using hF.hasFDerivAt
    simpa [Function.comp_def] using ho.comp 0 (coord_deriv t)
  have hw := (weight_diff s t).hasFDerivAt
  have hh := hw.mul hg
  have hh' : HasFDerivAt (fun u => weight s t u * infinityCoordinate f (u / (1 + u * t)))
      (fderiv ℝ (infinityCoordinate f) 0) 0 := by
    simpa [hf, weight_zero, Pi.mul_def] using hh
  exact (hh'.congr_of_eventuallyEq (coord_formula_eventually s t f)).fderiv

theorem sectionJet_one_unipotent_fixed_of_zero (s : ℝ) (t : ℂ) (f : PrincipalSeries s) (hf : infinityCoordinate f 0 = 0) :
    sectionJet s 1 (KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f) = sectionJet s 1 f := by
  apply Subtype.ext
  funext k v
  fin_cases k
  · simp [sectionJet, jetAtInfinity, iteratedFDeriv_zero_apply,
      infinityCoordinate_zero_unipotent_fixed]
  · simp only [sectionJet, jetAtInfinity, Fin.val_one,
      iteratedFDeriv_one_apply]
    rw [infinityCoordinate_fderiv_unipotent_fixed_of_zero s t f hf]
theorem sectionJet_one_zero_value (s : ℝ) (f : PrincipalSeries s) (hf : sectionJet s 1 f = 0) :
    infinityCoordinate f 0 = 0 := by
  have h := congrArg (fun j : JetSpace s 1 => j.val ⟨0, by omega⟩ (fun i => Fin.elim0 i)) hf
  simpa [sectionJet, jetAtInfinity, iteratedFDeriv_zero_apply] using h
noncomputable def closedCell_action (s : ℝ) (t : ℂ) : PrincipalSeries s →ₗ[ℂ] PrincipalSeries s where
  toFun := KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (upperUnipotent t))
  map_add' := by
    intro f g
    apply Subtype.ext
    funext h
    rfl
  map_smul' := by
    intro c f
    apply Subtype.ext
    funext h
    rfl
noncomputable def rhoOne (s : ℝ) (t : ℂ) : Module.End ℂ (JetSpace s 1) :=
  let J := sectionJetLinear s 1
  let A := J.comp (closedCell_action s t)
  let hker : J.ker ≤ A.ker := by
    intro f hf
    have hf' : sectionJet s 1 f = 0 := LinearMap.mem_ker.mp hf
    apply LinearMap.mem_ker.mpr
    change sectionJet s 1 (KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f) = 0
    rw [sectionJet_one_unipotent_fixed_of_zero s t f (sectionJet_one_zero_value s f hf'), hf']
  (J.ker.liftQ A hker).comp (J.quotKerEquivOfSurjective (sectionJet_surjective s 1)).symm.toLinearMap

private theorem closedCell_upper_zero : upperUnipotent 0 = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  simp [upperUnipotent]
private theorem closedCell_upper_add (t u : ℂ) : upperUnipotent (t + u) = upperUnipotent t * upperUnipotent u := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upperUnipotent, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem closedCell_comp_zero (F g : ℂ → ℂ) (n : ℕ)
    (hF : ContDiffAt ℝ n F (g 0)) (hg : ContDiffAt ℝ n g 0)
    (h : ∀ k ≤ n, iteratedFDeriv ℝ k F (g 0) = 0) :
    iteratedFDeriv ℝ n (F ∘ g) 0 = 0 := by
  rw [iteratedFDeriv_comp hF hg le_rfl]
  simp only [FormalMultilinearSeries.taylorComp]
  apply Finset.sum_eq_zero
  intro c _
  ext v
  simp [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    ftaylorSeries, h c.length c.length_le]
private theorem closedCell_product_jet_zero (F g : ℂ → ℂ) (n : ℕ)
    (hF : ContDiffAt ℝ n F 0) (hg : ContDiffAt ℝ n g 0)
    (h : ∀ k ≤ n, iteratedFDeriv ℝ k g 0 = 0) :
    iteratedFDeriv ℝ n (fun u => F u * g u) 0 = 0 := by
  obtain ⟨U, hU, hFU⟩ := hF.contDiffOn le_rfl (by simp)
  obtain ⟨V, hV, hgV⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨W, hWU, hWopen, hW0⟩ := mem_nhds_iff.mp (Filter.inter_mem hU hV)
  have hs : UniqueDiffOn ℝ W := hWopen.uniqueDiffOn
  have hfw := hFU.mono (fun _ hw => (hWU hw).1)
  have hgw := hgV.mono (fun _ hw => (hWU hw).2)
  have hb := norm_iteratedFDerivWithin_mul_le hfw hgw hs hW0 (le_refl (n : WithTop ℕ∞))
  have heq (k : ℕ) : iteratedFDerivWithin ℝ k (fun u => F u * g u) W 0 =
      iteratedFDeriv ℝ k (fun u => F u * g u) 0 :=
    iteratedFDerivWithin_of_isOpen k hWopen hW0
  rw [heq] at hb
  have hz (k : ℕ) (hk : k ≤ n) : iteratedFDerivWithin ℝ k g W 0 = 0 := by
    rw [iteratedFDerivWithin_of_isOpen k hWopen hW0, h k hk]
  have hb' : ‖iteratedFDeriv ℝ n (fun u => F u * g u) 0‖ ≤ 0 := by
    simpa only [hz _ (Nat.sub_le n _), norm_zero, mul_zero, Finset.sum_const_zero] using hb
  exact norm_eq_zero.mp (le_antisymm hb' (norm_nonneg _))
private theorem closedCell_weight_smooth (s : ℝ) (t : ℂ) (n : ℕ) :
    ContDiffAt ℝ n (fun u : ℂ => (Real.rpow
      (Complex.normSq ((1 + u * t)⁻¹ / (1 + u * t))) (1 / 2 + s) : ℂ)) 0 := by
  have hd : ContDiffAt ℝ n (fun x : ℂ => (1 + x * t)⁻¹ / (1 + x * t)) 0 := by
    have ha : ContDiffAt ℂ n (fun x : ℂ => 1 + x * t) 0 := by fun_prop
    exact ((ha.inv (by simp)).div ha (by simp)).restrict_scalars ℝ
  have hr := Complex.reCLM.contDiff.contDiffAt.comp 0 hd
  have hi := Complex.imCLM.contDiff.contDiffAt.comp 0 hd
  have hn : ContDiffAt ℝ n (fun x : ℂ => Complex.normSq ((1 + x * t)⁻¹ / (1 + x * t))) 0 :=
    (hr.mul hr).add (hi.mul hi)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (hn.rpow_const_of_ne (by simp))
private theorem closedCell_coord_smooth (t : ℂ) (n : ℕ) :
    ContDiffAt ℝ n (fun u : ℂ => u / (1 + u * t)) 0 := by
  have hd : ContDiffAt ℂ n (fun u : ℂ => u / (1 + u * t)) 0 := by
    apply contDiffAt_id.div
    · fun_prop
    · simp
  exact hd.restrict_scalars ℝ

theorem jetAtInfinity_unipotent_preserves_kernel (s : ℝ) (n : ℕ) (t : ℂ) (f : PrincipalSeries s) (hf : jetAtInfinity s n f = 0) :
    jetAtInfinity s n (KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f) = 0 := by
  rw [jetAtInfinity_eq_zero_iff] at hf ⊢
  intro k hk
  have hF : ContDiffAt ℝ k (infinityCoordinate f) 0 := (f.2.2.2.of_le (by simp)).contDiffAt
  have hc : iteratedFDeriv ℝ k ((infinityCoordinate f) ∘ (fun u : ℂ => u / (1 + u * t))) 0 = 0 :=
    closedCell_comp_zero _ _ k (by simpa using hF) (closedCell_coord_smooth t k) (by simpa using fun i hi => hf i (hi.trans hk))
  have hc' : ContDiffAt ℝ k ((infinityCoordinate f) ∘ (fun u : ℂ => u / (1 + u * t))) 0 :=
    (show ContDiffAt ℝ k (infinityCoordinate f) ((fun u : ℂ => u / (1 + u * t)) 0) by simpa using hF).comp 0 (closedCell_coord_smooth t k)
  have hm : iteratedFDeriv ℝ k (fun u : ℂ => (Real.rpow
      (Complex.normSq ((1 + u * t)⁻¹ / (1 + u * t))) (1 / 2 + s) : ℂ) *
      infinityCoordinate f (u / (1 + u * t))) 0 = 0 := by
    apply closedCell_product_jet_zero _ _ k (closedCell_weight_smooth s t k) hc'
    intro i hi
    exact closedCell_comp_zero _ _ i (by simpa using (hF.of_le (by exact_mod_cast hi)))
      (closedCell_coord_smooth t i) (by simpa using fun a ha => hf a ((ha.trans hi).trans hk))
  have he : infinityCoordinate (KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f) =ᶠ[nhds 0]
      fun u : ℂ => (Real.rpow (Complex.normSq ((1 + u * t)⁻¹ / (1 + u * t))) (1 / 2 + s) : ℂ) *
        infinityCoordinate f (u / (1 + u * t)) := by
    have hh : ∀ᶠ u : ℂ in nhds 0, 1 + u * t ≠ 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually_ne (by simp)
    filter_upwards [hh] with u hu
    rw [infinityCoordinate_unipotent_formula s u t hu f]
    simp [inductionWeight, complexAbs, Complex.normSq_eq_norm_sq, div_pow]
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  exact hm

noncomputable def closedCell_jetAction (s : ℝ) (n : ℕ) (t : ℂ) :
    Module.End ℂ (JetSpace s n) :=
  let J := sectionJetLinear s n
  let A := J.comp (closedCell_action s t)
  let hker : J.ker ≤ A.ker := by
    intro f hf
    have hf' : jetAtInfinity s n f = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hf)
    apply LinearMap.mem_ker.mpr
    exact Subtype.ext (jetAtInfinity_unipotent_preserves_kernel s n t f hf')
  (J.ker.liftQ A hker).comp
    (J.quotKerEquivOfSurjective (sectionJet_surjective s n)).symm.toLinearMap

private theorem closedCell_jetAction_act (s : ℝ) (n : ℕ) :
    IsJetAction s n (closedCell_jetAction s n) := by
  intro t f
  change closedCell_jetAction s n t ((sectionJetLinear s n) f) = _
  unfold closedCell_jetAction
  dsimp only
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
  erw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

theorem finite_jet_action_exists (s : ℝ) (n : ℕ) :
    ∃ ρ : ℂ → Module.End ℂ (JetSpace s n),
      IsJetAction s n ρ ∧ ρ 0 = 1 ∧
      (∀ t u : ℂ, ρ (t + u) = ρ t * ρ u) := by
  refine ⟨closedCell_jetAction s n, closedCell_jetAction_act s n, ?_, ?_⟩
  · ext j
    obtain ⟨f, rfl⟩ := sectionJet_surjective s n j
    rw [closedCell_jetAction_act s n 0 f, closedCell_upper_zero, map_one, pi_one]
    rfl
  · intro t u
    ext j
    obtain ⟨f, rfl⟩ := sectionJet_surjective s n j
    rw [Module.End.mul_apply, closedCell_jetAction_act s n,
      closedCell_jetAction_act s n, closedCell_jetAction_act s n,
      closedCell_upper_add, map_mul, pi_mul]

private theorem closedCell_part_size_one {n : ℕ} (c : OrderedFinpartition n) (hc : c.length = n)
    (i : Fin c.length) : c.partSize i = 1 := by
  have hsum : ∑ i : Fin c.length, c.partSize i = n := by
    simpa [Fintype.card_sigma] using Fintype.card_congr c.equivSigma
  have hsum' : ∑ i : Fin c.length, (1 : ℕ) = ∑ i : Fin c.length, c.partSize i := by
    simpa [hc] using hsum.symm
  exact ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun _ : Fin c.length => (1 : ℕ)) (g := c.partSize)
    (by intros j hj; exact c.partSize_pos j)).mp hsum' i (Finset.mem_univ _)).symm

private theorem closedCell_atomic_of_length {n : ℕ} (c : OrderedFinpartition n) (hc : c.length = n) :
    c = OrderedFinpartition.atomic n := by
  have hp := closedCell_part_size_one c hc
  rcases c with ⟨length, partSize, hpos, emb, hemb, hparts, hdisj, hcover⟩
  dsimp only at hc hp
  subst length
  have hp' : partSize = fun _ => 1 := funext hp
  subst partSize
  have hm : StrictMono (fun m : Fin n => emb m 0) := by simpa using hparts
  have he (i : Fin n) (j : Fin 1) : emb i j = i := by
    rw [Subsingleton.elim j 0]
    exact hm.apply_eq
  simp only [OrderedFinpartition.ext_iff]
  constructor
  · rfl
  · exact ⟨HEq.rfl, heq_of_eq (funext fun i => funext fun j => he i j)⟩

private theorem closedCell_comp_flat_top (n : ℕ) (F C : ℂ → ℂ)
    (hF : ContDiffAt ℝ n F 0) (hC : ContDiffAt ℝ n C 0) (h0 : C 0 = 0)
    (h1 : fderiv ℝ C 0 = ContinuousLinearMap.id ℝ ℂ)
    (hf : ∀ k < n, iteratedFDeriv ℝ k F 0 = 0) :
    iteratedFDeriv ℝ n (F ∘ C) 0 = iteratedFDeriv ℝ n F 0 := by
  classical
  rw [iteratedFDeriv_comp (by simpa [h0] using hF) hC le_rfl]
  simp only [FormalMultilinearSeries.taylorComp]
  rw [Finset.sum_eq_single (OrderedFinpartition.atomic n)]
  · ext v
    simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
      OrderedFinpartition.atomic_length, ftaylorSeries, h0]
    congr 1
    funext i
    change (iteratedFDeriv ℝ 1 C 0) (fun _ => v i) = v i
    simp [iteratedFDeriv_one_apply, h1]
  · intro c hc hca
    have hlt : c.length < n := lt_of_le_of_ne c.length_le (fun he => hca (closedCell_atomic_of_length c he))
    ext v
    simp [FormalMultilinearSeries.compAlongOrderedFinpartition_apply, ftaylorSeries,
      h0, hf c.length hlt]
  · simp

private theorem closedCell_mul_flat_top (n : ℕ) (W F : ℂ → ℂ)
    (hW : ContDiffAt ℝ n W 0) (hF : ContDiffAt ℝ n F 0) (h0 : W 0 = 0)
    (hf : ∀ k < n, iteratedFDeriv ℝ k F 0 = 0) :
    iteratedFDeriv ℝ n (fun x => W x * F x) 0 = 0 := by
  obtain ⟨u, hu, hWu⟩ := hW.contDiffOn le_rfl (by simp)
  obtain ⟨v, hv, hFv⟩ := hF.contDiffOn le_rfl (by simp)
  obtain ⟨s, hsuv, hsopen, hs0⟩ := mem_nhds_iff.mp (Filter.inter_mem hu hv)
  have hbound := norm_iteratedFDerivWithin_mul_le
    (hWu.mono (hsuv.trans Set.inter_subset_left))
    (hFv.mono (hsuv.trans Set.inter_subset_right)) hsopen.uniqueDiffOn hs0 (n := n) le_rfl
  have heq (k : ℕ) (G : ℂ → ℂ) : iteratedFDerivWithin ℝ k G s 0 = iteratedFDeriv ℝ k G 0 :=
    iteratedFDerivWithin_of_isOpen k hsopen hs0
  simp only [heq] at hbound
  apply norm_le_zero_iff.mp
  refine hbound.trans_eq (Finset.sum_eq_zero ?_)
  intro i hi
  by_cases hi0 : i = 0
  · subst i
    simp [norm_iteratedFDeriv_zero, h0]
  · rw [hf (n-i) (by have := Finset.mem_range.mp hi; omega)]
    simp

theorem infinityCoordinate_iteratedFDeriv_unipotent_fixed_of_lower_zero
    (s : ℝ) (t : ℂ) (n : ℕ) (f : PrincipalSeries s)
    (hf : ∀ k < n, iteratedFDeriv ℝ k (infinityCoordinate f) 0 = 0) :
    iteratedFDeriv ℝ n
      (infinityCoordinate (KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f)) 0 =
      iteratedFDeriv ℝ n (infinityCoordinate f) 0 := by
  let F : ℂ → ℂ := infinityCoordinate f
  let C : ℂ → ℂ := fun u => u / (1 + u * t)
  let G : ℂ → ℂ := F ∘ C
  have hF : ContDiffAt ℝ n F 0 := (f.2.2.2.of_le (by simp)).contDiffAt
  have hC : ContDiffAt ℝ n C 0 := closedCell_coord_smooth t n
  have hC0 : C 0 = 0 := by simp [C]
  have hG : ContDiffAt ℝ n G 0 :=
    (show ContDiffAt ℝ n F (C 0) by simpa [hC0] using hF).comp 0 hC
  have hW : ContDiffAt ℝ n (weight s t) 0 := closedCell_weight_smooth s t n
  have hlow : ∀ k < n, iteratedFDeriv ℝ k G 0 = 0 := by
    intro k hk
    exact closedCell_comp_zero F C k (by simpa [hC0] using hF.of_le (by exact_mod_cast hk.le))
      (hC.of_le (by exact_mod_cast hk.le)) (by simpa [hC0] using fun i hi => hf i (hi.trans_lt hk))
  have hzero : iteratedFDeriv ℝ n (fun u => (weight s t u - 1) * G u) 0 = 0 :=
    closedCell_mul_flat_top n _ G (hW.sub contDiffAt_const) hG
      (by simp [weight_zero]) hlow
  have htop : iteratedFDeriv ℝ n G 0 = iteratedFDeriv ℝ n F 0 :=
    closedCell_comp_flat_top n F C hF hC hC0 (coord_deriv t).fderiv hf
  have he : (fun u => weight s t u * G u) =
      (fun u => (weight s t u - 1) * G u) + G := by
    funext u
    simp only [Pi.add_apply]
    ring
  rw [((coord_formula_eventually s t f).iteratedFDeriv ℝ n).eq_of_nhds]
  change iteratedFDeriv ℝ n (fun u => weight s t u * G u) 0 = _
  rw [he, iteratedFDeriv_add_apply ((hW.sub contDiffAt_const).mul hG) hG, hzero, zero_add, htop]

private theorem closedCell_difference_flat (s : ℝ) (t : ℂ) (m : ℕ)
    (f : PrincipalSeries s)
    (hf : ∀ k < m, iteratedFDeriv ℝ k (infinityCoordinate f) 0 = 0) :
    ∀ k ≤ m, iteratedFDeriv ℝ k
      (infinityCoordinate ((closedCell_action s t - 1) f)) 0 = 0 := by
  intro k hk
  have hfix := infinityCoordinate_iteratedFDeriv_unipotent_fixed_of_lower_zero
    s t k f (fun i hi => hf i (hi.trans_le hk))
  have hsmooth : ContDiffAt ℝ k (infinityCoordinate f) 0 :=
    (f.2.2.2.of_le (by simp)).contDiffAt
  have hactsmooth : ContDiffAt ℝ k
      (infinityCoordinate (KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f)) 0 :=
    (((KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f).2.2.2).of_le (by simp)).contDiffAt
  change iteratedFDeriv ℝ k
    (infinityCoordinate (KPCplxPrincipalSeriesCharts.pi s (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f) -
      infinityCoordinate f) 0 = 0
  rw [iteratedFDeriv_sub_apply hactsmooth hsmooth, hfix, sub_self]

theorem finite_jet_unipotent_action (s : ℝ) (n : ℕ) :
    ∃ ρ : ℂ → Module.End ℂ (JetSpace s n),
      IsJetAction s n ρ ∧
      ρ 0 = 1 ∧
      (∀ t u : ℂ, ρ (t + u) = ρ t * ρ u) ∧
      (∀ t : ℂ, (ρ t - (1 : Module.End ℂ (JetSpace s n))) ^ (n + 1) = 0) := by
  obtain ⟨ρ, hact, h0, hmul⟩ := finite_jet_action_exists s n
  refine ⟨ρ, hact, h0, hmul, ?_⟩
  intro t
  let D : Module.End ℂ (PrincipalSeries s) := closedCell_action s t - 1
  have hdiff : ∀ f : PrincipalSeries s,
      (ρ t - 1) (sectionJet s n f) = sectionJet s n (D f) := by
    intro f
    rw [LinearMap.sub_apply, Module.End.one_apply, hact]
    change _ = sectionJetLinear s n (D f)
    rw [show D f = closedCell_action s t f - f by rfl, map_sub]
    rfl
  have hpow : ∀ m : ℕ, ∀ f : PrincipalSeries s,
      ((ρ t - 1) ^ m) (sectionJet s n f) = sectionJet s n ((D ^ m) f) := by
    intro m
    induction m with
    | zero => intro f; rfl
    | succ m ih =>
      intro f
      rw [pow_succ, Module.End.mul_apply, hdiff, ih, pow_succ, Module.End.mul_apply]
  have hflat : ∀ m : ℕ, ∀ f : PrincipalSeries s,
      ∀ k < m, iteratedFDeriv ℝ k (infinityCoordinate ((D ^ m) f)) 0 = 0 := by
    intro m
    induction m with
    | zero => intro f k hk; omega
    | succ m ih =>
      intro f k hk
      rw [pow_succ', Module.End.mul_apply]
      exact closedCell_difference_flat s t m ((D ^ m) f) (ih f) k (by omega)
  apply LinearMap.ext
  intro j
  obtain ⟨f, rfl⟩ := sectionJet_surjective s n j
  rw [hpow]
  apply Subtype.ext
  change jetAtInfinity s n ((D ^ (n + 1)) f) = 0
  rw [jetAtInfinity_eq_zero_iff]
  intro k hk
  apply hflat (n + 1) f k
  omega

theorem finite_jet_only_trivial_character (s : ℝ) (n : ℕ)
    (ρ : ℂ → Module.End ℂ (JetSpace s n)) (hρ : IsJetAction s n ρ)
    (ψ : AddChar ℂ Circle) (L : JetSpace s n →ₗ[ℂ] ℂ) (hL : L ≠ 0)
    (heigen : ∀ (t : ℂ) (j : JetSpace s n), L (ρ t j) = (ψ t : ℂ) * L j) :
    ψ = 1 := by

  obtain ⟨ρ', hρ'act, _, _, hρ'nil⟩ := finite_jet_unipotent_action s n
  have hρ_eq : ρ = ρ' := by
    funext t
    ext j
    obtain ⟨f, rfl⟩ := sectionJet_surjective s n j
    rw [hρ t f, hρ'act t f]
  obtain ⟨j0, hj0⟩ : ∃ j : JetSpace s n, L j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hL (LinearMap.ext h)
  ext t
  have hnil : (ρ t - 1) ^ (n + 1) = 0 := by
    rw [hρ_eq]; exact hρ'nil t
  have hstep : ∀ m : ℕ, ∀ j : JetSpace s n,
      L (((ρ t - 1) ^ m) j) = ((ψ t : ℂ) - 1) ^ m * L j := by
    intro m
    induction m with
    | zero => intro j; simp
    | succ m ih =>
        intro j
        rw [pow_succ, Module.End.mul_apply, ih]
        have h1 : L ((ρ t - 1) j) = ((ψ t : ℂ) - 1) * L j := by
          have hsub : (ρ t - 1) j = ρ t j - j := by
            rw [LinearMap.sub_apply, Module.End.one_apply]
          rw [hsub, map_sub, heigen]
          ring
        rw [h1]; ring
  have hkey := hstep (n + 1) j0
  rw [hnil] at hkey
  simp only [LinearMap.zero_apply, map_zero] at hkey
  have hpow : ((ψ t : ℂ) - 1) ^ (n + 1) = 0 :=
    (mul_eq_zero.mp hkey.symm).resolve_right hj0
  have hc : (ψ t : ℂ) = 1 :=
    sub_eq_zero.mp ((pow_eq_zero_iff (Nat.succ_ne_zero n)).mp hpow)
  rw [AddChar.one_apply]
  exact hc.trans Circle.coe_one.symm

theorem closed_cell_no_nontrivial_eigen_distribution
    (ψ : AddChar ℂ Circle) (hne : ψ ≠ 1)
    (T : PrincipalSeries positiveParameter →L[ℂ] ℂ)
    (hsupport : SupportedAtInfinity positiveParameter T)
    (heigen : IsEigenDistribution positiveParameter ψ T) : T = 0 := by
  obtain ⟨n, L, hL⟩ := supportedAtInfinity_factors_finite_jet positiveParameter T hsupport
  obtain ⟨ρ, hρact, -, -, -⟩ := finite_jet_unipotent_action positiveParameter n
  have hLzero : L = 0 := by
    by_contra hLne
    exact hne (finite_jet_only_trivial_character positiveParameter n ρ hρact ψ L hLne
      (fun t j => by
        obtain ⟨f, rfl⟩ := sectionJet_surjective positiveParameter n j
        rw [hρact t f, ← hL (KPCplxPrincipalSeriesCharts.pi positiveParameter
          (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) f), ← hL f]
        exact heigen t f))
  apply ContinuousLinearMap.ext
  intro f
  rw [hL f, hLzero]
  rfl

end DedekindZetaZeroFree.KPCplxClosedCellJets

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Kirillov.TensorShuffle
section









open scoped TensorProduct
noncomputable section
namespace DedekindZetaZeroFree.KPKirillovFiniteTensor.ShuffleHelpers
variable {ι : Type*} [Fintype ι] (S J : ι → Type*)
 [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
 [∀ i, AddCommGroup (J i)] [∀ i, Module ℂ (J i)]
def shuffle : ((⨂[ℂ] i, S i) ⊗[ℂ] (⨂[ℂ] i, J i)) ≃ₗ[ℂ] (⨂[ℂ] i, S i ⊗[ℂ] J i) :=
 ((Basis.piTensorProduct fun i => Module.Free.chooseBasis ℂ (S i)).tensorProduct
 (Basis.piTensorProduct fun i => Module.Free.chooseBasis ℂ (J i))).equiv
 (Basis.piTensorProduct fun i => (Module.Free.chooseBasis ℂ (S i)).tensorProduct (Module.Free.chooseBasis ℂ (J i)))
 { toFun := fun p i => (p.1 i, p.2 i)
   invFun := fun p => (fun i => (p i).1, fun i => (p i).2)
   left_inv := by intro p; rfl
   right_inv := by intro p; rfl }
lemma shuffle_eq : (shuffle S J).toLinearMap = TensorProduct.lift (PiTensorProduct.map₂ (fun i => TensorProduct.mk ℂ (S i) (J i))) := by
 apply ((Basis.piTensorProduct fun i => Module.Free.chooseBasis ℂ (S i)).tensorProduct
 (Basis.piTensorProduct fun i => Module.Free.chooseBasis ℂ (J i))).ext
 intro p
 change shuffle S J _ = _
 unfold shuffle
 rw [Module.Basis.equiv_apply]
 simp only [Module.Basis.tensorProduct_apply', Basis.piTensorProduct_apply, TensorProduct.lift.tmul, PiTensorProduct.map₂_tprod_tprod, TensorProduct.mk_apply]
 rfl
@[simp] lemma shuffle_tmul (f : ∀ i, S i) (e : ∀ i, J i) :
 shuffle S J ((PiTensorProduct.tprod ℂ f) ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ e)) = PiTensorProduct.tprod ℂ (fun i => f i ⊗ₜ[ℂ] e i) := by
 change (shuffle S J).toLinearMap _ = _
 rw [shuffle_eq]
 simp only [TensorProduct.lift.tmul, PiTensorProduct.map₂_tprod_tprod, TensorProduct.mk_apply]
end DedekindZetaZeroFree.KPKirillovFiniteTensor.ShuffleHelpers

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Kirillov.TensorSlotCoinvariants
section







noncomputable section
open scoped TensorProduct
namespace DedekindZetaZeroFree.KPKirillovFiniteTensorProve

variable {R : Type*} [CommRing R] {I : Type*} [Fintype I]
  {S : I → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)]
  {E : Type*} [AddCommGroup E] [Module R E]
  {G : Type*} [Monoid G]

theorem slot_relationSpan_eq_top [DecidableEq I] (i : I) (ρ : Representation R G (S i))
    (σ : Representation R G ((⨂[R] j, S j) ⊗[R] E))
    (hσ : ∀ g f e, σ g (PiTensorProduct.tprod R f ⊗ₜ[R] e) =
      PiTensorProduct.tprod R (Function.update f i (ρ g (f i))) ⊗ₜ[R] e)
    (hρ : Representation.Coinvariants.ker ρ = ⊤) :
    Representation.Coinvariants.ker σ = ⊤ := by
  classical
  let Q := Representation.Coinvariants.ker σ
  have hpure (f : ∀ j, S j) (e : E) :
      PiTensorProduct.tprod R f ⊗ₜ[R] e ∈ Q := by
    let L : S i →ₗ[R] (⨂[R] j, S j) ⊗[R] E :=
      ((TensorProduct.mk R (⨂[R] j, S j) E).flip e).comp
        ((PiTensorProduct.tprod R).toLinearMap f i)
    have hL (x : S i) : L x =
        PiTensorProduct.tprod R (Function.update f i x) ⊗ₜ[R] e := rfl
    have hcomm (g : G) (x : S i) : σ g (L x) = L (ρ g x) := by
      rw [hL, hσ, hL]
      simp only [Function.update_self, Function.update_idem]
    have hle : Representation.Coinvariants.ker ρ ≤ Q.comap L := by
      apply Submodule.span_le.mpr
      rintro x ⟨⟨g, y⟩, rfl⟩
      change L (ρ g y - y) ∈ Q
      rw [map_sub, ← hcomm]
      exact Representation.Coinvariants.sub_mem_ker g (L y)
    have hx : f i ∈ Representation.Coinvariants.ker ρ := by rw [hρ]; trivial
    have hm := hle hx
    change L (f i) ∈ Q at hm
    simpa only [hL, Function.update_eq_self] using hm
  apply eq_top_iff.mpr
  suffices hall : ∀ x, x ∈ Q from fun x _ => hall x
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact Q.zero_mem
  | tmul f e =>
    induction f using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      rw [TensorProduct.smul_tmul]
      exact hpure f (r • e)
    | add a b ha hb =>
      rw [TensorProduct.add_tmul]
      exact Q.add_mem ha hb
  | add a b ha hb => exact Q.add_mem ha hb

theorem relationSpan_eq_top_of_surjective
    {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (ρ : Representation R G A) (σ : Representation R G B) (L : A →ₗ[R] B)
    (hL : Function.Surjective L) (hcomm : ∀ g x, L (ρ g x) = σ g (L x))
    (hρ : Representation.Coinvariants.ker ρ = ⊤) :
    Representation.Coinvariants.ker σ = ⊤ := by
  have hle : Representation.Coinvariants.ker ρ ≤
      (Representation.Coinvariants.ker σ).comap L := by
    apply Submodule.span_le.mpr
    rintro x ⟨⟨g, y⟩, rfl⟩
    change L (ρ g y - y) ∈ Representation.Coinvariants.ker σ
    rw [map_sub, hcomm]
    exact Representation.Coinvariants.sub_mem_ker g (L y)
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨x, rfl⟩ := hL y
  apply hle
  rw [hρ]
  trivial

end DedekindZetaZeroFree.KPKirillovFiniteTensorProve

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Induction.CovariantSampling
section







namespace DedekindZetaZeroFree.CovariantSampling

variable {G : Type*} [Group G]

def V_J (C J : Subgroup G) (chi : C →* ℂ) : Submodule ℂ (G → ℂ) where
  carrier := {f | (∀ (c : C) (g : G), f (c.val * g) = chi c * f g) ∧
    (∀ (j : J) (g : G), f (g * j.val) = f g)}
  zero_mem' := by simp
  add_mem' := by
    intro f h hf hh
    constructor
    · intro c g
      change f (c.val * g) + h (c.val * g) = chi c * (f g + h g)
      rw [hf.1, hh.1, mul_add]
    · intro j g
      change f (g * j.val) + h (g * j.val) = f g + h g
      rw [hf.2, hh.2]
  smul_mem' := by
    intro a f hf
    constructor
    · intro c g
      change a * f (c.val * g) = chi c * (a * f g)
      rw [hf.1, mul_left_comm]
    · intro j g
      change a * f (g * j.val) = a * f g
      rw [hf.2]

@[simp] theorem mem_V_J (C J : Subgroup G) (chi : C →* ℂ) (f : G → ℂ) :
    f ∈ V_J C J chi ↔
      (∀ (c : C) (g : G), f (c.val * g) = chi c * f g) ∧
      (∀ (j : J) (g : G), f (g * j.val) = f g) := Iff.rfl

theorem covariance {C J : Subgroup G} {chi : C →* ℂ}
    (f : V_J C J chi) (c : C) (g : G) :
    f.val (c.val * g) = chi c * f.val g := f.property.1 c g

theorem right_fixed {C J : Subgroup G} {chi : C →* ℂ}
    (f : V_J C J chi) (j : J) (g : G) :
    f.val (g * j.val) = f.val g := f.property.2 j g

def rightTranslate (C K J : Subgroup G) (chi : C →* ℂ)
    (hnormalize : ∀ (k : K) (j : J), k.val⁻¹ * j.val * k.val ∈ J)
    (k : K) : V_J C J chi →ₗ[ℂ] V_J C J chi where
  toFun f := ⟨fun g => f.val (g * k.val), by
    constructor
    · intro c g
      simpa only [mul_assoc] using f.property.1 c (g * k.val)
    · intro j g
      let j' : J := ⟨k.val⁻¹ * j.val * k.val, hnormalize k j⟩
      have heq : (g * j.val) * k.val = (g * k.val) * j'.val := by
        dsimp [j']
        simp only [mul_assoc, mul_inv_cancel_left]
      change f.val ((g * j.val) * k.val) = f.val (g * k.val)
      rw [heq]
      exact f.property.2 j' (g * k.val)⟩
  map_add' f h := by rfl
  map_smul' a f := by rfl

@[simp] theorem rightTranslate_apply (C K J : Subgroup G) (chi : C →* ℂ)
    (hnormalize : ∀ (k : K) (j : J), k.val⁻¹ * j.val * k.val ∈ J)
    (k : K) (f : V_J C J chi) (g : G) :
    (rightTranslate C K J chi hnormalize k f).val g = f.val (g * k.val) := rfl

def rho_J (C K J : Subgroup G) (chi : C →* ℂ)
    (hnormalize : ∀ (k : K) (j : J), k.val⁻¹ * j.val * k.val ∈ J) :
    Representation ℂ K (V_J C J chi) where
  toFun := rightTranslate C K J chi hnormalize
  map_one' := by
    ext f g
    simp [rightTranslate]
  map_mul' k l := by
    ext f g
    simp [rightTranslate, mul_assoc]

@[simp] theorem rho_J_apply (C K J : Subgroup G) (chi : C →* ℂ)
    (hnormalize : ∀ (k : K) (j : J), k.val⁻¹ * j.val * k.val ∈ J)
    (k : K) (f : V_J C J chi) (g : G) :
    (rho_J C K J chi hnormalize k f).val g = f.val (g * k.val) := rfl

def sampleMap (C K J : Subgroup G) (chi : C →* ℂ)
    (hnormalize : ∀ (k : K) (j : J), k.val⁻¹ * j.val * k.val ∈ J)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (tau : Representation ℂ K W) (n : ℕ) (r : Fin n → G) :
    tau.IntertwiningMap (rho_J C K J chi hnormalize) →ₗ[ℂ]
      (Fin n → Module.Dual ℂ W) where
  toFun T i :=
    { toFun := fun w => (T w).val (r i)
      map_add' := by
        intro w v
        simp only [map_add, Submodule.coe_add, Pi.add_apply]
      map_smul' := by
        intro a w
        simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply] }
  map_add' T U := by
    ext i w
    rfl
  map_smul' a T := by
    ext i w
    rfl

@[simp] theorem sampleMap_apply (C K J : Subgroup G) (chi : C →* ℂ)
    (hnormalize : ∀ (k : K) (j : J), k.val⁻¹ * j.val * k.val ∈ J)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (tau : Representation ℂ K W) (n : ℕ) (r : Fin n → G)
    (T : tau.IntertwiningMap (rho_J C K J chi hnormalize)) (i : Fin n) (w : W) :
    sampleMap C K J chi hnormalize tau n r T i w = (T w).val (r i) := rfl

end DedekindZetaZeroFree.CovariantSampling

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Induction.FiniteDimensionalIntertwiners
section






namespace DedekindZetaZeroFree.CovariantSampling

variable {G : Type*} [Group G]

theorem sampleMap_injective
    (C K J : Subgroup G) (chi : C →* ℂ) (n : ℕ) (r : Fin n → G)
    (hcover : ∀ g : G, ∃ (i : Fin n) (c : C) (k : K) (j : J),
      g = c.val * r i * k.val * j.val)
    (hnormalize : ∀ (k : K) (j : J), k.val⁻¹ * j.val * k.val ∈ J)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (tau : Representation ℂ K W) :
    Function.Injective (sampleMap C K J chi hnormalize tau n r) := by
  intro T U h
  ext w g
  obtain ⟨i, c, k, j, rfl⟩ := hcover g
  rw [right_fixed, right_fixed]
  rw [mul_assoc, covariance, covariance]
  have hs : (T (tau k w)).val (r i) = (U (tau k w)).val (r i) :=
    congrArg (fun s => s i (tau k w)) h
  have ht := congrArg (fun f : V_J C J chi => f.val (r i))
    (Representation.IntertwiningMap.isIntertwining tau
      (rho_J C K J chi hnormalize) T k w)
  have hu := congrArg (fun f : V_J C J chi => f.val (r i))
    (Representation.IntertwiningMap.isIntertwining tau
      (rho_J C K J chi hnormalize) U k w)
  simp only [rho_J_apply] at ht hu
  change chi c * (T w).val (r i * k.val) =
    chi c * (U w).val (r i * k.val)
  rw [← ht, ← hu, hs]

theorem intertwiningMap_finiteDimensional
    (C K J : Subgroup G) (chi : C →* ℂ) (n : ℕ) (r : Fin n → G)
    (hcover : ∀ g : G, ∃ (i : Fin n) (c : C) (k : K) (j : J),
      g = c.val * r i * k.val * j.val)
    (hnormalize : ∀ (k : K) (j : J), k.val⁻¹ * j.val * k.val ∈ J)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (tau : Representation ℂ K W) :
    FiniteDimensional ℂ (tau.IntertwiningMap (rho_J C K J chi hnormalize)) := by
  exact FiniteDimensional.of_injective
    (sampleMap C K J chi hnormalize tau n r)
    (sampleMap_injective C K J chi n r hcover hnormalize tau)

end DedekindZetaZeroFree.CovariantSampling

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Compact.RepresentativeDensity
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/







/-!
Vendored from TauCetiProject/TauCeti at 66f3330c1cbabafd0f5b3ea4a646c43e23105ee2,
`TauCeti/RepresentationTheory/Compact/RepresentativeDensity.lean`. Original Apache-2.0 copyright and authors retained.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: retain only the generic compact-group density slice; adapt imports and visibility.
The selected declarations are adapted to the current module interface.
License: repository root LICENSE (Apache-2.0).
-/



open MeasureTheory Set

namespace DedekindZetaZeroFree.TauCeti

section CompactGroup

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

variable (𝕜 G) in

theorem dense_representativeSubmodule : Dense (representativeSubmodule 𝕜 G : Set C(G, 𝕜)) := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  intro f
  rw [← closure_closure (s := (representativeSubmodule 𝕜 G : Set C(G, 𝕜)))]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨k, hk, hle⟩ :=
    exists_isMollifier_norm_convolutionCLM_toLp_sub_le 𝕜 f (half_pos hε) Filter.univ_mem
  refine ⟨convolutionCLM k (ContinuousMap.toLp 2 (haarProb G) 𝕜 f),
    convolutionCLM_mem_closure_representativeSubmodule k hk.inv_apply_eq_conj _, ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact hle.trans_lt (half_lt_self hε)

end CompactGroup

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.SpectralDeformation
section






noncomputable section
namespace DedekindZetaZeroFree.KPReferenceChange.StandardComplexImage.FamilyCorrect
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxHarmonicIntertwinerSpectrum
open MeasureTheory Filter

def height (g : ComplexGL2) : ℝ :=
  (‖((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ)‖ / bottomRowNormSq g) ^ 2

def twist (s : ℂ) (g : ComplexGL2) : ℂ :=
  Complex.exp (s * (Real.log (height g) : ℂ))

def plusValue (f : PrincipalSeries positiveParameter) (s : ℂ) (g : ComplexGL2) : ℂ :=
  twist s g * f g

def chamber : Set ℂ := {s | (-1 / 6 : ℝ) < s.re}

theorem height_pos (g : ComplexGL2) : 0 < height g := by
  have hb := bottom_pos g
  have hd : 0 < ‖((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ)‖ :=
    norm_pos_iff.mpr (Matrix.GeneralLinearGroup.det g).ne_zero
  exact pow_pos (div_pos hd hb) _

@[simp] theorem twist_zero (g : ComplexGL2) : twist 0 g = 1 := by
  simp [twist]

@[simp] theorem plusValue_zero (f : PrincipalSeries positiveParameter) (g : ComplexGL2) :
    plusValue f 0 g = f g := by
  simp [plusValue]

theorem height_upperTriangular (a d : ℂˣ) (b : ℂ) (g : ComplexGL2) :
    height (upperTriangular a d b * g) = complexAbs ((a : ℂ) / (d : ℂ)) * height g := by
  have hb : bottomRowNormSq (upperTriangular a d b * g) =
      ‖(d : ℂ)‖ ^ 2 * bottomRowNormSq g := by
    simp [bottomRowNormSq, upperTriangular, Matrix.mul_apply, Fin.sum_univ_two,
      norm_mul, mul_pow]
    ring
  have hd : ‖((Matrix.GeneralLinearGroup.det (upperTriangular a d b * g) : ℂˣ) : ℂ)‖ =
      ‖(a : ℂ)‖ * ‖(d : ℂ)‖ * ‖((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ)‖ := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_mul, upperTriangular,
      Matrix.det_fin_two, norm_mul]
  have hdn : ‖(d : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr d.ne_zero
  simp only [height, hb, hd, complexAbs, norm_div]
  field_simp [hdn, (bottom_pos g).ne']
  <;> ring

theorem twist_upperTriangular (s : ℂ) (a d : ℂˣ) (b : ℂ) (g : ComplexGL2) :
    twist s (upperTriangular a d b * g) =
      Complex.exp (s * (Real.log (complexAbs ((a : ℂ) / (d : ℂ))) : ℂ)) * twist s g := by
  have ha : 0 < complexAbs ((a : ℂ) / (d : ℂ)) := by
    unfold complexAbs
    exact pow_pos (norm_pos_iff.mpr (div_ne_zero a.ne_zero d.ne_zero)) _
  rw [twist, height_upperTriangular, Real.log_mul ha.ne' (height_pos g).ne']
  simp only [Complex.ofReal_add, mul_add, Complex.exp_add, twist]

theorem plusValue_covariance (f : PrincipalSeries positiveParameter) (s : ℂ)
    (a d : ℂˣ) (b : ℂ) (g : ComplexGL2) :
    plusValue f s (upperTriangular a d b * g) =
      ((inductionWeight positiveParameter a d : ℂ) *
        Complex.exp (s * (Real.log (complexAbs ((a : ℂ) / (d : ℂ))) : ℂ))) *
          plusValue f s g := by
  rw [plusValue, twist_upperTriangular, f.property.1]
  unfold plusValue
  ring

theorem height_open (z : ℂ) :
    height (weyl * upperUnipotent z) = (1 + ‖z‖ ^ 2)⁻¹ ^ 2 := by
  simp [height, bottomRowNormSq, weyl, upperUnipotent,
    Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_mul, Matrix.det_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem height_infinity (z : ℂ) :
    height (lowerUnipotent z) = (1 + ‖z‖ ^ 2)⁻¹ ^ 2 := by
  simp [height, bottomRowNormSq, lowerUnipotent,
    Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, add_comm]

theorem twist_chart_smooth (s : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ =>
      Complex.exp (s * (Real.log ((1 + ‖z‖ ^ 2)⁻¹ ^ 2) : ℂ))) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => 1 + ‖z‖ ^ 2) := by
    simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    exact contDiff_const.add ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))
  have hh := (hc.inv (by intro z; positivity)).pow 2
  have hl := hh.log (by
    intro z
    exact pow_ne_zero 2 (inv_ne_zero (by positivity : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0)))
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hl)).cexp

theorem plusValue_charts_smooth (f : PrincipalSeries positiveParameter) (s : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (openCoordinate (plusValue f s)) ∧
    ContDiff ℝ (⊤ : ℕ∞) (infinityCoordinate (plusValue f s)) := by
  have ho : openCoordinate (plusValue f s) = fun z =>
      Complex.exp (s * (Real.log ((1 + ‖z‖ ^ 2)⁻¹ ^ 2) : ℂ)) * openCoordinate f z := by
    funext z
    simp only [openCoordinate, plusValue, twist, height_open]
  have hi : infinityCoordinate (plusValue f s) = fun z =>
      Complex.exp (s * (Real.log ((1 + ‖z‖ ^ 2)⁻¹ ^ 2) : ℂ)) * infinityCoordinate f z := by
    funext z
    simp only [infinityCoordinate, plusValue, twist, height_infinity]
  rw [ho, hi]
  exact ⟨(twist_chart_smooth s).mul f.property.2.1,
    (twist_chart_smooth s).mul f.property.2.2⟩

def realTwisted (f : PrincipalSeries positiveParameter) (r : ℝ) :
    PrincipalSeries (positiveParameter + r) := by
  refine ⟨plusValue f (r : ℂ), ?_, (plusValue_charts_smooth f (r : ℂ)).1,
    (plusValue_charts_smooth f (r : ℂ)).2⟩
  intro a d b g
  rw [plusValue_covariance]
  congr 1
  have hp : 0 < complexAbs ((a : ℂ) / (d : ℂ)) := by
    exact pow_pos (norm_pos_iff.mpr (div_ne_zero a.ne_zero d.ne_zero)) _
  change (((complexAbs ((a : ℂ) / (d : ℂ))) ^ (1 / 2 + positiveParameter) : ℝ) : ℂ) *
    Complex.exp ((r : ℂ) * (Real.log (complexAbs ((a : ℂ) / (d : ℂ))) : ℂ)) =
    (((complexAbs ((a : ℂ) / (d : ℂ))) ^ (1 / 2 + (positiveParameter + r)) : ℝ) : ℂ)
  simp only [Real.rpow_def_of_pos hp, Complex.ofReal_exp]
  rw [← Complex.ofReal_mul, ← Complex.exp_add, ← Complex.ofReal_add]
  congr 1
  push_cast
  ring

@[simp] theorem norm_plusValue (f : PrincipalSeries positiveParameter) (s : ℂ)
    (g : ComplexGL2) : ‖plusValue f s g‖ = ‖realTwisted f s.re g‖ := by
  simp only [plusValue, twist, realTwisted, norm_mul, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem transition_norm (r : ℝ) (f : PrincipalSeries r) (x : ℂ)
    (hx : 1 ≤ ‖x‖) :
    ‖openCoordinate f x‖ = ‖x‖ ^ (-2 * (1 + 2 * r)) *
      ‖infinityCoordinate f x⁻¹‖ := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx; norm_num at hx
  have h := coordinate_transition r f x⁻¹ (inv_ne_zero hx0)
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hw : transitionWeight r x⁻¹ = ‖x‖ ^ (2 * (1 + 2 * r)) := by
    simp only [transitionWeight, norm_inv, Real.rpow_eq_pow]
    rw [Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
    congr 1
    ring
  rw [inv_inv, hw] at h
  have hn := congrArg norm h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hxp _)] at hn
  have hr : ‖x‖ ^ (-2 * (1 + 2 * r)) * ‖x‖ ^ (2 * (1 + 2 * r)) = 1 := by
    rw [← Real.rpow_add hxp]; simp
  rw [hn, ← mul_assoc, hr, one_mul]

theorem openCoordinate_envelope (r : ℝ) (hr : 0 < r) (f : PrincipalSeries r) (x : ℂ) :
    ‖openCoordinate f x‖ ≤ (2 : ℝ) ^ (2 * (1 + 2 * r)) * chartSeminorm r 0 f *
      (1 + ‖x‖) ^ (-2 * (1 + 2 * r)) := by
  have hs : 0 ≤ chartSeminorm r 0 f := apply_nonneg _ _
  have ht : -2 * (1 + 2 * r) ≤ 0 := by linarith
  by_cases hx : 1 ≤ ‖x‖
  · have hxi : x⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_inv]
      exact inv_le_one_of_one_le₀ hx
    have hi := infinityCoordinate_norm_le_chartSeminorm_zero r f x⁻¹ hxi
    have hp : ‖x‖ ^ (-2 * (1 + 2 * r)) ≤
        (2 : ℝ) ^ (2 * (1 + 2 * r)) * (1 + ‖x‖) ^ (-2 * (1 + 2 * r)) := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 + ‖x‖) / 2)
        (by linarith : (1 + ‖x‖) / 2 ≤ ‖x‖) ht
      rw [Real.div_rpow (by positivity) (by positivity)] at h
      have hn : -2 * (1 + 2 * r) = -(2 * (1 + 2 * r)) := by ring
      rw [hn, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at h
      rw [hn]
      simpa only [mul_comm] using h
    rw [transition_norm r f x hx]
    calc
      _ ≤ ‖x‖ ^ (-2 * (1 + 2 * r)) * chartSeminorm r 0 f :=
        mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ ((2 : ℝ) ^ (2 * (1 + 2 * r)) * (1 + ‖x‖) ^ (-2 * (1 + 2 * r))) *
          chartSeminorm r 0 f := mul_le_mul_of_nonneg_right hp hs
      _ = _ := by ring
  · have hball : x ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using (le_of_not_ge hx)
    have ho := openCoordinate_norm_le_chartSeminorm_zero r f x hball
    have hw : 1 ≤ (2 : ℝ) ^ (2 * (1 + 2 * r)) * (1 + ‖x‖) ^ (-2 * (1 + 2 * r)) := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 1 + ‖x‖)
        (by linarith [le_of_not_ge hx] : 1 + ‖x‖ ≤ (2 : ℝ)) ht
      have he : (2 : ℝ) ^ (2 * (1 + 2 * r)) * (2 : ℝ) ^ (-2 * (1 + 2 * r)) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; simp
      calc
        1 = (2 : ℝ) ^ (2 * (1 + 2 * r)) * (2 : ℝ) ^ (-2 * (1 + 2 * r)) := he.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by norm_num) _)
    calc
      ‖openCoordinate f x‖ ≤ chartSeminorm r 0 f := ho
      _ = 1 * chartSeminorm r 0 f := by ring
      _ ≤ ((2 : ℝ) ^ (2 * (1 + 2 * r)) * (1 + ‖x‖) ^ (-2 * (1 + 2 * r))) *
          chartSeminorm r 0 f := mul_le_mul_of_nonneg_right hw hs
      _ = _ := by ring

theorem real_intertwiner_integrable (β : ℂˣ) (r : ℝ) (hr : 0 < r)
    (f : PrincipalSeries r) (g : ComplexGL2) :
    Integrable (fun x : ℂ => f (weyl * upperUnipotent x * g)) (characterHaar β) := by
  letI := characterHaar_isAddHaarMeasure β
  let F := KPCplxPrincipalSeriesCharts.rightTranslate r g f
  change Integrable (openCoordinate F) (characterHaar β)
  have hw : Integrable (fun x : ℂ => (1 + ‖x‖) ^ (-2 * (1 + 2 * r)))
      (characterHaar β) := by
    rw [show -2 * (1 + 2 * r) = -(2 * (1 + 2 * r)) by ring]
    apply integrable_one_add_norm
    simp only [Complex.finrank_real_complex]
    norm_num
    linarith
  exact (hw.const_mul ((2 : ℝ) ^ (2 * (1 + 2 * r)) * chartSeminorm r 0 F)).mono'
    F.property.2.1.continuous.aestronglyMeasurable
    (Eventually.of_forall (openCoordinate_envelope r hr F))

private theorem height_orbit_continuous (g : ComplexGL2) :
    Continuous (fun x : ℂ => height (weyl * upperUnipotent x * g)) := by
  have he : (fun x : ℂ => height (weyl * upperUnipotent x * g)) = fun x =>
      (‖((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ)‖ /
        (‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + x * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 +
         ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + x * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1‖ ^ 2)) ^ 2 := by
    funext x
    simp [height, bottomRowNormSq, weyl, upperUnipotent,
      Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_mul, Matrix.det_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, norm_sub_rev]
  rw [he]
  apply Continuous.pow
  apply Continuous.div continuous_const
  · fun_prop
  · intro x
    have hb := bottom_pos (weyl * upperUnipotent x * g)
    simpa [bottomRowNormSq, weyl, upperUnipotent, Matrix.mul_apply, Fin.sum_univ_two]
      using hb.ne'

private theorem plusValue_orbit_continuous (f : PrincipalSeries positiveParameter)
    (s : ℂ) (g : ComplexGL2) :
    Continuous (fun x : ℂ => plusValue f s (weyl * upperUnipotent x * g)) := by
  unfold plusValue twist
  apply Continuous.mul
  · exact (continuous_const.mul (Complex.continuous_ofReal.comp
      ((height_orbit_continuous g).log (fun x => (height_pos _).ne')))).cexp
  · exact (KPCplxPrincipalSeriesCharts.rightTranslate positiveParameter g f).property.2.1.continuous

theorem chamber_integrable (β : ℂˣ) (s : ℂ) (hs : s ∈ chamber)
    (f : PrincipalSeries positiveParameter) (g : ComplexGL2) :
    Integrable (fun x : ℂ => plusValue f s (weyl * upperUnipotent x * g)) (characterHaar β) := by
  have hr : 0 < positiveParameter + s.re := by
    change -1 / 6 < s.re at hs
    change 0 < 1 / 6 + s.re
    linarith
  exact ((real_intertwiner_integrable β _ hr (realTwisted f s.re) g).norm).mono'
    (plusValue_orbit_continuous f s g).aestronglyMeasurable
    (Eventually.of_forall (fun x => (norm_plusValue f s _).le))

end DedekindZetaZeroFree.KPReferenceChange.StandardComplexImage.FamilyCorrect

end
