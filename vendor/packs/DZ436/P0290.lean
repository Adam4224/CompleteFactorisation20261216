-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0283
public import DZ436.P0278
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import DZ436.P0253
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Rep.Iso
public import DZ436.P0276
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.Length
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.HarmonicPolynomials.HomogeneousTrace
section







noncomputable section
namespace DedekindZetaZeroFree.HarmonicVendor.HomogeneousRaw
open KPCplxCharacterHaar KPCplxHarmonicIntertwinerSpectrum
open scoped BigOperators

abbrev Polynomial := MvPolynomial (Fin 3) ℂ
abbrev Harmonic (ℓ : ℕ) := ↥(harmonicPolynomials ℓ)

def sphereMatrix (g : ComplexSU2) : Matrix (Fin 3) (Fin 3) ℂ :=
  let a := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  let b := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  fun i j => (((!![
    b.re^2-b.im^2-a.re^2+a.im^2, 2*b.re*b.im-2*a.re*a.im, -2*a.re*b.re-2*a.im*b.im;
    -2*b.re*b.im-2*a.re*a.im, b.re^2-b.im^2+a.re^2-a.im^2, -2*a.im*b.re+2*a.re*b.im;
    2*a.re*b.re-2*a.im*b.im, 2*a.re*b.im+2*a.im*b.re, b.re^2+b.im^2-a.re^2-a.im^2]
      : Matrix (Fin 3) (Fin 3) ℝ) i j) : ℂ)

private lemma top_entries (g : ComplexSU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = star ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ∧
    (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -star ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  have hg := Matrix.specialUnitaryGroup.star_eq_adjugate g
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hg
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hg
  simp [Matrix.star_eq_conjTranspose, Matrix.adjugate_fin_two, Matrix.trace_fin_two] at h00
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hg
  simp [Matrix.star_eq_conjTranspose, Matrix.adjugate_fin_two] at h10
  exact ⟨h00.symm, by simpa using (neg_eq_iff_eq_neg.mpr h10).symm⟩

theorem sphereMatrix_mul (g h : ComplexSU2) :
    sphereMatrix (g * h) = sphereMatrix h * sphereMatrix g := by
  obtain ⟨hg0,hg1⟩ := top_entries h
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [sphereMatrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
      hg0,hg1, Complex.mul_re, Complex.mul_im] <;> ring

theorem sphereMatrix_one : sphereMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sphereMatrix]

def coefficientAction (g : ComplexSU2) : Polynomial →ₐ[ℂ] Polynomial :=
  MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (sphereMatrix g i j) * MvPolynomial.X j)

theorem coefficientAction_one (p : Polynomial) : coefficientAction 1 p = p := by
  have h : coefficientAction 1 = AlgHom.id ℂ Polynomial := by
    ext i
    simp [coefficientAction, sphereMatrix_one, Matrix.one_apply]
  exact congrArg (fun f : Polynomial →ₐ[ℂ] Polynomial => f p) h

theorem coefficientAction_mul (g h : ComplexSU2) (p : Polynomial) :
    coefficientAction (g * h) p = coefficientAction g (coefficientAction h p) := by
  have hh : coefficientAction (g * h) = (coefficientAction g).comp (coefficientAction h) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [coefficientAction, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum,
      map_mul, MvPolynomial.aeval_C, sphereMatrix_mul, Matrix.mul_apply]
    simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc, ← MvPolynomial.C_mul,
      ← map_sum]
    simp only [MvPolynomial.algebraMap_eq, map_sum, Finset.sum_mul, ← MvPolynomial.C_mul]
    rw [Finset.sum_comm]
  exact congrArg (fun f : Polynomial →ₐ[ℂ] Polynomial => f p) hh

def u : Polynomial := MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1
def v : Polynomial := MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1
def w : Polynomial := MvPolynomial.X 2

theorem torus_weights (z : Circle) :
    coefficientAction (TauCeti.SU2.torusHom z) u = (z : ℂ)^2 • u ∧
    coefficientAction (TauCeti.SU2.torusHom z) v = (z : ℂ)^(-2 : ℤ) • v ∧
    coefficientAction (TauCeti.SU2.torusHom z) w = w := by
  have hz : (z : ℂ) = ((z : ℂ).re : ℂ) + Complex.I * ((z : ℂ).im : ℂ) := by
    exact (Complex.re_add_im _).symm.trans (by ring)
  have hinv : ((z : ℂ)^2)⁻¹ = (starRingEnd ℂ (z : ℂ)) ^ 2 := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_pow]
  have hn : (((z : ℂ).re : ℂ)^2 + ((z : ℂ).im : ℂ)^2) = 1 := by
    have h : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, pow_two] using Circle.normSq_coe z
    exact_mod_cast h
  simp only [coefficientAction, u, v, w, map_add, map_sub, map_mul,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C]
  simp only [sphereMatrix, TauCeti.SU2.coe_torusHom, TauCeti.SU2.torusMatrix,
    Fin.sum_univ_succ, Circle.coe_inv, Complex.inv_re, Complex.inv_im]
  simp
  rw [hinv]
  constructor
  · rw [hz]
    simp only [MvPolynomial.smul_eq_C_mul, map_pow, map_add, map_mul]
    have hI : (MvPolynomial.C Complex.I : Polynomial)^2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    ring_nf
    have hI3 : (MvPolynomial.C Complex.I : Polynomial)^3 = -MvPolynomial.C Complex.I := by
      rw [pow_succ, hI]; ring
    simp [hI, hI3, map_ofNat]
    ring
  constructor
  · rw [hz]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      MvPolynomial.smul_eq_C_mul, map_pow, map_neg]
    have hI : (MvPolynomial.C Complex.I : Polynomial)^2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    ring_nf
    have hI3 : (MvPolynomial.C Complex.I : Polynomial)^3 = -MvPolynomial.C Complex.I := by
      rw [pow_succ, hI]; ring
    simp [hI, hI3, map_ofNat]
    ring
  · simpa only [map_add, map_pow, map_one] using congrArg (MvPolynomial.C (σ := Fin 3)) hn

abbrev Homogeneous (n : ℕ) := ↥(MvPolynomial.homogeneousSubmodule (Fin 3) ℂ n)

instance homogeneousFiniteDimensional (n : ℕ) : FiniteDimensional ℂ (Homogeneous n) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin 3) ℂ n)

theorem coefficientAction_homogeneous (n : ℕ) (g : ComplexSU2) (p : Homogeneous n) :
    coefficientAction g p ∈ MvPolynomial.homogeneousSubmodule (Fin 3) ℂ n := by
  classical
  have hp : (p : Polynomial).IsHomogeneous n := p.property
  change ((coefficientAction g) (p : Polynomial)).IsHomogeneous n
  simpa only [one_mul, coefficientAction] using hp.aeval
    (fun i => ∑ j, MvPolynomial.C (sphereMatrix g i j) * MvPolynomial.X j)
    (fun i => MvPolynomial.IsHomogeneous.sum _ _ _
      (fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ _))

def homogeneousRepresentation (n : ℕ) : Representation ℂ ComplexSU2 (Homogeneous n) where
  toFun g :=
    { toFun p := ⟨coefficientAction g p, coefficientAction_homogeneous n g p⟩
      map_add' p q := Subtype.ext (map_add _ _ _)
      map_smul' c p := Subtype.ext (map_smul _ _ _) }
  map_one' := by
    apply LinearMap.ext
    intro p
    exact Subtype.ext (coefficientAction_one p)
  map_mul' g h := by
    apply LinearMap.ext
    intro p
    exact Subtype.ext (coefficientAction_mul g h p)

abbrev HomogeneousExponent (n : ℕ) := {d : Fin 3 →₀ ℕ | d.degree = n}

open MvPolynomial

private lemma chalf : (C (1/2 : ℂ) : MvPolynomial (Fin 3) ℂ) * 2 = 1 := by
  have h := congrArg (C (σ := Fin 3)) (show (1/2 : ℂ) * 2 = 1 by norm_num)
  simpa only [map_mul, map_ofNat, map_one] using h
private lemma cI : (C Complex.I : MvPolynomial (Fin 3) ℂ)^2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]
def uvwSub : Polynomial →ₐ[ℂ] Polynomial := aeval ![u,v,w]
def uvwInv : Polynomial →ₐ[ℂ] Polynomial := aeval ![C (1/2 : ℂ) * (X 0 + X 1), C (1/(2*Complex.I) : ℂ) * (X 0 - X 1), X 2]
lemma uvw_left : uvwInv.comp uvwSub = AlgHom.id ℂ Polynomial := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [uvwInv,uvwSub,u,v,w, div_eq_mul_inv, mul_inv_rev] <;>
    ring_nf <;> (try simp only [cI]) <;>
    solve | rfl | (convert congrArg (fun p : Polynomial => p * X 0) chalf using 1 <;> ring) |
      (convert congrArg (fun p : Polynomial => p * X 1) chalf using 1 <;> ring)
lemma uvw_right : uvwSub.comp uvwInv = AlgHom.id ℂ Polynomial := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [uvwInv,uvwSub,u,v,w, div_eq_mul_inv, mul_inv_rev] <;>
    ring_nf <;> (try simp only [cI]) <;>
    solve | rfl | (convert congrArg (fun p : Polynomial => p * X 0) chalf using 1 <;> ring) |
      (convert congrArg (fun p : Polynomial => p * X 1) chalf using 1 <;> ring)
lemma uvw_hom (n : ℕ) (p : Homogeneous n) : (uvwSub p).IsHomogeneous n := by
  have hv (i : Fin 3) : (![u,v,w] i).IsHomogeneous 1 := by
    fin_cases i
    · exact (isHomogeneous_X ℂ 0).add (isHomogeneous_C_mul_X _ _)
    · exact (isHomogeneous_X ℂ 0).sub (isHomogeneous_C_mul_X _ _)
    · exact isHomogeneous_X ℂ 2
  simpa [uvwSub] using p.property.aeval ![u,v,w] hv
lemma inv_hom (n : ℕ) (p : Homogeneous n) : (uvwInv p).IsHomogeneous n := by
  have hv (i : Fin 3) : (![C (1/2 : ℂ) * (X 0 + X 1), C (1/(2*Complex.I) : ℂ) * (X 0 - X 1), X 2] i : Polynomial).IsHomogeneous 1 := by
    fin_cases i
    · exact ((isHomogeneous_X ℂ 0).add (isHomogeneous_X ℂ 1)).C_mul _
    · exact ((isHomogeneous_X ℂ 0).sub (isHomogeneous_X ℂ 1)).C_mul _
    · exact isHomogeneous_X ℂ 2
  simpa [uvwInv] using p.property.aeval _ hv
def uvwEquiv (n : ℕ) : Homogeneous n ≃ₗ[ℂ] Homogeneous n where
  toFun p := ⟨uvwSub p, uvw_hom n p⟩
  invFun p := ⟨uvwInv p, inv_hom n p⟩
  map_add' p q := Subtype.ext (map_add _ _ _)
  map_smul' c p := Subtype.ext (map_smul _ _ _)
  left_inv p := Subtype.ext (congrArg (fun f : Polynomial →ₐ[ℂ] Polynomial => f p) uvw_left)
  right_inv p := Subtype.ext (congrArg (fun f : Polynomial →ₐ[ℂ] Polynomial => f p) uvw_right)
def xyzBasis (n : ℕ) : Module.Basis (HomogeneousExponent n) ℂ (Homogeneous n) :=
  (basisRestrictSupport ℂ {d : Fin 3 →₀ ℕ | d.degree = n}).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported (Fin 3) ℂ n).symm)

theorem homogeneous_uvw_basis (n : ℕ) :
    ∃ b : Module.Basis (HomogeneousExponent n) ℂ (Homogeneous n),
      ∀ d, (b d : Polynomial) = u ^ (d.val 0) * v ^ (d.val 1) * w ^ (d.val 2) := by
  refine ⟨(xyzBasis n).map (uvwEquiv n), ?_⟩
  intro d
  change uvwSub ((xyzBasis n) d) = _
  have hb : ((xyzBasis n) d : Polynomial) = monomial d.val 1 := by
    change AddMonoidAlgebra.ofCoeff
      (((Finsupp.supportedEquivFinsupp (R := ℂ) (M := ℂ) {d : Fin 3 →₀ ℕ | d.degree = n}).symm (Finsupp.single d 1)) : (Fin 3 →₀ ℕ) →₀ ℂ) = _
    rw [Finsupp.supportedEquivFinsupp_symm_single]
    rfl
  rw [hb]
  rw [uvwSub, aeval_monomial]
  simp [Finsupp.prod_fintype, Fin.prod_univ_three]

private lemma uvw_eigen (n : ℕ) (z : Circle) (d : HomogeneousExponent n) :
    coefficientAction (TauCeti.SU2.torusHom z) (u ^ d.val 0 * v ^ d.val 1 * w ^ d.val 2) =
    (z : ℂ) ^ (2 * ((d.val 0 : ℤ) - (d.val 1 : ℤ))) •
      (u ^ d.val 0 * v ^ d.val 1 * w ^ d.val 2) := by
  obtain ⟨hu,hv,hw⟩ := torus_weights z
  simp only [map_mul, map_pow, hu,hv,hw, smul_eq_C_mul, mul_pow]
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have he : ((z : ℂ)^2) ^ d.val 0 * ((z : ℂ)^(-2 : ℤ)) ^ d.val 1 =
      (z : ℂ) ^ (2 * ((d.val 0 : ℤ) - (d.val 1 : ℤ))) := by
    rw [← zpow_natCast (z : ℂ) 2]
    norm_num only [Nat.cast_ofNat]
    rw [← zpow_natCast ((z : ℂ) ^ (2 : ℤ)) (d.val 0),
      ← zpow_mul, ← zpow_natCast ((z : ℂ) ^ (-2 : ℤ)) (d.val 1), ← zpow_mul,
      ← zpow_add₀ hz]
    congr 1
    ring
  simp only [← map_pow]
  calc
    _ = C (((z : ℂ)^2) ^ d.val 0 * ((z : ℂ)^(-2 : ℤ)) ^ d.val 1) *
      (u ^ d.val 0 * v ^ d.val 1 * w ^ d.val 2) := by rw [map_mul]; ring
    _ = _ := by rw [he]
private lemma exponent_sum (n : ℕ) (d : HomogeneousExponent n) : d.val 0 + d.val 1 + d.val 2 = n := by
  have hd : d.val.degree = n := d.property
  simpa only [Finsupp.degree_eq_sum, Fin.sum_univ_three] using hd

theorem homogeneous_torus_trace (n : ℕ) (z : Circle) :
    (homogeneousRepresentation n).character (TauCeti.SU2.torusHom z) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n - a + 1),
        (z : ℂ) ^ (2 * ((a : ℤ) - (b : ℤ))) := by
  classical
  letI : Fintype (HomogeneousExponent n) := (Finsupp.finite_of_degree_eq (σ := Fin 3) n).fintype
  obtain ⟨b,hb⟩ := homogeneous_uvw_basis n
  have he (d : HomogeneousExponent n) : homogeneousRepresentation n (TauCeti.SU2.torusHom z) (b d) =
      (z : ℂ) ^ (2 * ((d.val 0 : ℤ) - (d.val 1 : ℤ))) • b d := by
    apply Subtype.ext
    change coefficientAction _ (b d : Polynomial) = _
    change coefficientAction _ (b d : Polynomial) = _ • (b d : Polynomial)
    rw [hb]
    exact uvw_eigen n z d
  change LinearMap.trace ℂ _ _ = _
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, he, map_smul, Module.Basis.repr_self,
    Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  trans ∑ x ∈ (Finset.range (n+1)).sigma (fun a => Finset.range (n-a+1)),
    (z : ℂ) ^ (2 * ((x.1 : ℤ) - (x.2 : ℤ)))
  swap
  · exact Finset.sum_sigma _ _ _
  apply Finset.sum_bij (fun d _ => ⟨d.val 0,d.val 1⟩)
  · intro d hd
    have hs := exponent_sum n d
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · intro d hd e he hde
    apply Subtype.ext
    have h0 : d.val 0 = e.val 0 := congrArg Sigma.fst hde
    have h1 : d.val 1 = e.val 1 := by simpa using congrArg (fun x : Σ _ : ℕ, ℕ => x.2) hde
    have hs := exponent_sum n d
    have ht := exponent_sum n e
    ext i
    fin_cases i <;> simp_all <;> omega
  · intro x hx
    have hx' := Finset.mem_sigma.mp hx
    have ha := Finset.mem_range.mp hx'.1
    have hb := Finset.mem_range.mp hx'.2
    let d : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![x.1,x.2,n-x.1-x.2]
    have hd : d.degree = n := by
      simp [Finsupp.degree_eq_sum, Fin.sum_univ_three, d]
      omega
    refine ⟨⟨d,hd⟩, Finset.mem_univ _, ?_⟩
    rfl
  · intro d hd
    rfl

end DedekindZetaZeroFree.HarmonicVendor.HomogeneousRaw

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.HarmonicPolynomials.EquivariantFischer
section








noncomputable section
namespace DedekindZetaZeroFree.HarmonicVendor.HomogeneousRaw
open KPCplxHarmonicIntertwinerSpectrum KPCplxCharacterHaar
open scoped BigOperators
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
lemma radius_homogeneous : radiusQuadratic.IsHomogeneous 2 := by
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

theorem laplacian_radius_pow {q : MvPolynomial (Fin 3) ℂ} {degree : ℕ}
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

lemma lap_hom {p : MvPolynomial (Fin 3) ℂ} {n : ℕ}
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

theorem homogeneous_fischer {p : MvPolynomial (Fin 3) ℂ} {degree : ℕ}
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

private lemma bottom_norm (g : ComplexSU2) :
    ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re^2 +
    ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0).im^2 +
    ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re^2 +
    ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1).im^2 = 1 := by
  have hg := g.property.1.2
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) hg
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
    Complex.mul_re, sq] at hh
  nlinarith
private lemma rows (g : ComplexSU2) (i k : Fin 3) :
    ∑ j, sphereMatrix g i j * sphereMatrix g k j = if i=k then 1 else 0 := by
  have hn := bottom_norm g
  have hnc := congrArg (fun x : ℝ => (x : ℂ)) hn
  push_cast at hnc
  have hh : ( (((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re : ℂ)^2 +
    (((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0).im : ℂ)^2 +
    (((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re : ℂ)^2 +
    (((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1).im : ℂ)^2 )^2 = 1 := by rw [hnc]; norm_num
  fin_cases i <;> fin_cases k <;> simp [sphereMatrix, Fin.sum_univ_three] <;>
    solve | ring | (convert hh using 1 <;> ring)
private lemma cols (g : ComplexSU2) (i k : Fin 3) :
    ∑ j, sphereMatrix g j i * sphereMatrix g j k = if i=k then 1 else 0 := by
  have hn := bottom_norm g
  have hnc := congrArg (fun x : ℝ => (x : ℂ)) hn
  push_cast at hnc
  have hh : ( (((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re : ℂ)^2 +
    (((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0).im : ℂ)^2 +
    (((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re : ℂ)^2 +
    (((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1).im : ℂ)^2 )^2 = 1 := by rw [hnc]; norm_num
  fin_cases i <;> fin_cases k <;> simp [sphereMatrix, Fin.sum_univ_three] <;>
    solve | ring | (convert hh using 1 <;> ring)

noncomputable def linearSubstitution (A : Matrix (Fin 3) (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j)

private theorem pderiv_linearSubstitution (A : Matrix (Fin 3) (Fin 3) ℂ)
    (p : MvPolynomial (Fin 3) ℂ) (j : Fin 3) :
    MvPolynomial.pderiv j (linearSubstitution A p) =
      ∑ i, MvPolynomial.C (A i j) * linearSubstitution A (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [linearSubstitution]
  | add p q ihp ihq =>
      simp only [map_add, ihp, ihq, mul_add, Finset.sum_add_distrib]
  | mul_X p i ih =>
      simp only [map_mul, linearSubstitution, MvPolynomial.aeval_X]
      rw [MvPolynomial.pderiv_mul]
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        map_add, map_mul, map_sum, MvPolynomial.pderiv_C, zero_mul, zero_add]
      unfold linearSubstitution at ih
      rw [ih]
      simp [Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib,
        Pi.single_apply, mul_add, mul_ite, mul_assoc, mul_comm, mul_left_comm]

private theorem polynomialLaplacian_linearSubstitution (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ i k, ∑ j, A i j * A k j = if i = k then 1 else 0)
    (p : MvPolynomial (Fin 3) ℂ) :
    polynomialLaplacian (linearSubstitution A p) = linearSubstitution A (polynomialLaplacian p) := by
  classical
  simp only [polynomialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply,
    map_sum]
  change (∑ j, MvPolynomial.pderiv j (MvPolynomial.pderiv j (linearSubstitution A p))) =
    ∑ j, linearSubstitution A (MvPolynomial.pderiv j (MvPolynomial.pderiv j p))
  simp only [pderiv_linearSubstitution, map_sum, MvPolynomial.pderiv_C_mul]
  simp only [pderiv_linearSubstitution, Finset.mul_sum, ← mul_assoc, ← MvPolynomial.C_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum]
  simp_rw [hA]
  simp

theorem coefficientAction_harmonic (n : ℕ) (g : ComplexSU2) (p : Harmonic n) :
    coefficientAction g p ∈ harmonicPolynomials n := by
  refine ⟨coefficientAction_homogeneous n g ⟨p.val, p.property.1⟩, ?_⟩
  change polynomialLaplacian (linearSubstitution (sphereMatrix g) p.val) = 0
  rw [polynomialLaplacian_linearSubstitution _ (rows g)]
  have hp : polynomialLaplacian p.val = 0 := p.property.2
  rw [hp, map_zero]

def harmonicRepresentation (n : ℕ) : Representation ℂ ComplexSU2 (Harmonic n) where
  toFun g :=
    { toFun p := ⟨coefficientAction g p, coefficientAction_harmonic n g p⟩
      map_add' p q := Subtype.ext (map_add _ _ _)
      map_smul' c p := Subtype.ext (map_smul _ _ _) }
  map_one' := by
    apply LinearMap.ext
    intro p
    exact Subtype.ext (coefficientAction_one p)
  map_mul' g h := by
    apply LinearMap.ext
    intro p
    exact Subtype.ext (coefficientAction_mul g h p)

instance harmonicFiniteDimensional (n : ℕ) : FiniteDimensional ℂ (Harmonic n) :=
  Submodule.finiteDimensional_of_le inf_le_left

theorem coefficientAction_radius (g : ComplexSU2) :
    coefficientAction g radiusQuadratic = radiusQuadratic := by
  simp only [radiusQuadratic, map_sum, map_pow, coefficientAction, pow_two, map_mul, aeval_X,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2
    intro j
    arg 2
    intro i
    arg 2
    intro k
    rw [mul_mul_mul_comm, ← C_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum, cols]
  simp

def radialLap (n : ℕ) : Homogeneous n →ₗ[ℂ] Homogeneous n where
  toFun p := ⟨polynomialLaplacian (radiusQuadratic * p.val), by
    simpa using lap_hom (radius_homogeneous.mul p.property)⟩
  map_add' p q := by apply Subtype.ext; simp [mul_add]
  map_smul' c p := by apply Subtype.ext; simp [mul_smul_comm]
private lemma radialLap_surj (n : ℕ) : Function.Surjective (radialLap n) := by
  intro q
  obtain ⟨h,hh,he⟩ := homogeneous_fischer q.property
  let c (k : ℕ) : ℂ :=
    2 * ((k+1 : ℕ) : ℂ) * (2 * ((n - 2*k : ℕ) : ℂ) + 2 * ((k+1 : ℕ) : ℂ) + 1)
  let p : Polynomial := ∑ k ∈ Finset.range (n/2+1), radiusQuadratic^k * ((c k)⁻¹ • h k)
  have hp : p.IsHomogeneous n := by
    apply IsHomogeneous.sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hs : (radiusQuadratic^k * ((c k)⁻¹ • h k)).IsHomogeneous (2*k + (n-2*k)) :=
      (radius_homogeneous.pow k).mul ((harmonicPolynomials _).smul_mem (c k)⁻¹ (hh k (by omega))).1
    convert hs using 1 <;> omega
  refine ⟨⟨p,hp⟩, ?_⟩
  apply Subtype.ext
  change polynomialLaplacian (radiusQuadratic * p) = q.val
  rw [he]
  dsimp [p]
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hhk := hh k (by omega)
  have hg : ((c k)⁻¹ • h k) ∈ harmonicPolynomials (n - 2*k) :=
    (harmonicPolynomials _).smul_mem _ hhk
  have hc : c k ≠ 0 := by
    dsimp [c]
    norm_cast
  rw [← mul_assoc, ← pow_succ', laplacian_radius_pow hg.1]
  have hz : polynomialLaplacian ((c k)⁻¹ • h k) = 0 := hg.2
  change _ + c k • (radiusQuadratic ^ (k+1-1) * ((c k)⁻¹ • h k)) = _
  rw [hz]
  simp only [mul_zero, zero_add, Nat.add_sub_cancel, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ hc, one_smul]
private lemma radialLap_inj (n : ℕ) : Function.Injective (radialLap n) :=
  (LinearMap.injective_iff_surjective).mpr (radialLap_surj n)

theorem equivariant_fischer_split (n : ℕ) :
    ∃ e : (Representation.prod (harmonicRepresentation (n + 2))
        (homogeneousRepresentation n)).Equiv (homogeneousRepresentation (n + 2)),
      ∀ h p, (e (h, p) : Polynomial) = (h : Polynomial) + radiusQuadratic * (p : Polynomial) := by
  let f : (Representation.prod (harmonicRepresentation (n+2)) (homogeneousRepresentation n)).IntertwiningMap
      (homogeneousRepresentation (n+2)) :=
    { toFun hp := ⟨hp.1.val + radiusQuadratic * hp.2.val,
        hp.1.property.1.add (by simpa [Nat.add_comm] using radius_homogeneous.mul hp.2.property)⟩
      map_add' p q := by apply Subtype.ext; simp; ring
      map_smul' c p := by apply Subtype.ext; simp [mul_smul_comm]
      isIntertwining' g := by
        apply LinearMap.ext
        intro hp
        apply Subtype.ext
        change coefficientAction g hp.1.val + radiusQuadratic * coefficientAction g hp.2.val =
          coefficientAction g (hp.1.val + radiusQuadratic * hp.2.val)
        simp [coefficientAction_radius, map_add, map_mul] }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hxy' : x.1.val + radiusQuadratic * x.2.val = y.1.val + radiusQuadratic * y.2.val :=
        congrArg (fun z : Homogeneous (n+2) => z.val) hxy
      have hxl : polynomialLaplacian x.1.val = 0 := x.1.property.2
      have hyl : polynomialLaplacian y.1.val = 0 := y.1.property.2
      have hl := congrArg polynomialLaplacian hxy'
      simp only [map_add, hxl, hyl, zero_add] at hl
      have hp : x.2 = y.2 := radialLap_inj n (Subtype.ext hl)
      have hhp : x.1 = y.1 := by
        apply Subtype.ext
        rw [hp] at hxy'
        exact add_right_cancel hxy'
      exact Prod.ext hhp hp
    · intro q
      let l : Homogeneous n := ⟨polynomialLaplacian q.val, by simpa using lap_hom q.property⟩
      obtain ⟨p,hp⟩ := radialLap_surj n l
      have hp' : polynomialLaplacian (radiusQuadratic * p.val) = polynomialLaplacian q.val :=
        congrArg (fun z : Homogeneous n => z.val) hp
      let h : Harmonic (n+2) := ⟨q.val - radiusQuadratic * p.val,
        q.property.sub (by simpa [Nat.add_comm] using radius_homogeneous.mul p.property), by
          change polynomialLaplacian (q.val - radiusQuadratic * p.val) = 0
          rw [map_sub, hp', sub_self]⟩
      refine ⟨(h,p), ?_⟩
      apply Subtype.ext
      change q.val - radiusQuadratic * p.val + radiusQuadratic * p.val = q.val
      ring
  exact ⟨f.ofBijective hf, fun h p => rfl⟩

theorem equivariant_fischer_low (n : ℕ) (hn : n ≤ 1) :
    ∃ e : (harmonicRepresentation n).Equiv (homogeneousRepresentation n),
      ∀ h, (e h : Polynomial) = (h : Polynomial) := by
  let f : (harmonicRepresentation n).IntertwiningMap (homogeneousRepresentation n) :=
    { toFun p := ⟨p.val,p.property.1⟩
      map_add' p q := rfl
      map_smul' c p := rfl
      isIntertwining' g := by ext p; rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      apply Subtype.ext
      exact congrArg (fun x : Homogeneous n => (x : Polynomial)) h
    · intro p
      refine ⟨⟨p.val, p.property, ?_⟩, rfl⟩
      change polynomialLaplacian p.val = 0
      have hp : p.val.IsHomogeneous n := p.property
      have hzero {q : Polynomial} (hq : q.IsHomogeneous 0) (i : Fin 3) : pderiv i q = 0 := by
        rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hq
        rw [hq, pderiv_C]
      change (∑ i : Fin 3, pderiv i (pderiv i p.val)) = 0
      apply Finset.sum_eq_zero
      intro i hi
      apply hzero
      convert hp.pderiv using 1
      omega
  exact ⟨f.ofBijective hf, fun h => rfl⟩

theorem homogeneous_character_recurrence (n : ℕ) (g : ComplexSU2) :
    (homogeneousRepresentation (n + 2)).character g =
      (harmonicRepresentation (n + 2)).character g + (homogeneousRepresentation n).character g := by
  obtain ⟨e, he⟩ := equivariant_fischer_split n
  rw [← Representation.char_iso e]
  exact Representation.char_prod _ _ g

theorem homogeneous_character_zero (g : ComplexSU2) :
    (homogeneousRepresentation 0).character g = (harmonicRepresentation 0).character g := by
  obtain ⟨e, he⟩ := equivariant_fischer_low 0 (by omega)
  exact congrFun (Representation.char_iso e).symm g

theorem homogeneous_character_one (g : ComplexSU2) :
    (homogeneousRepresentation 1).character g = (harmonicRepresentation 1).character g := by
  obtain ⟨e, he⟩ := equivariant_fischer_low 1 (by omega)
  exact congrFun (Representation.char_iso e).symm g

end DedekindZetaZeroFree.HarmonicVendor.HomogeneousRaw

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.HarmonicPolynomials.SymmetricPowerAction
section








noncomputable section
namespace DedekindZetaZeroFree.HarmonicVendor
open KPCplxCharacterHaar KPCplxHarmonicIntertwinerSpectrum
open scoped BigOperators
open scoped ComplexConjugate

abbrev Polynomial := MvPolynomial (Fin 3) ℂ
abbrev Harmonic (ℓ : ℕ) := ↥(harmonicPolynomials ℓ)

def Q (x : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![x 2, x 0 - Complex.I * x 1; x 0 + Complex.I * x 1, -x 2]

def sphereMatrix (g : ComplexSU2) : Matrix (Fin 3) (Fin 3) ℂ :=
  let a := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  let b := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  fun i j => (((!![
    b.re^2-b.im^2-a.re^2+a.im^2, 2*b.re*b.im-2*a.re*a.im, -2*a.re*b.re-2*a.im*b.im;
    -2*b.re*b.im-2*a.re*a.im, b.re^2-b.im^2+a.re^2-a.im^2, -2*a.im*b.re+2*a.re*b.im;
    2*a.re*b.re-2*a.im*b.im, 2*a.re*b.im+2*a.im*b.re, b.re^2+b.im^2-a.re^2-a.im^2]
      : Matrix (Fin 3) (Fin 3) ℝ) i j) : ℂ)

def S (g : ComplexSU2) (x : Fin 3 → ℂ) : Fin 3 → ℂ := (sphereMatrix g).mulVec x

private theorem hopf_top00 (g : ComplexSU2) : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = star ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) (Matrix.specialUnitaryGroup.star_eq_adjugate g)
  simp only [Matrix.adjugate_fin_two, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at h
  exact h.symm
private theorem hopf_top01 (g : ComplexSU2) : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -star ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) (Matrix.specialUnitaryGroup.star_eq_adjugate g)
  simp only [Matrix.adjugate_fin_two, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at h
  simpa only [neg_neg] using congrArg Neg.neg h.symm

private theorem hopf_Q_injective : Function.Injective Q := by
  intro x y h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
  simp [Q] at h00 h01 h10
  funext i
  fin_cases i
  · change x 0 = y 0
    linear_combination (h01 + h10) / 2
  · change x 1 = y 1
    linear_combination (norm := (ring_nf; simp [Complex.I_sq])) Complex.I * (h01 - h10) / 2
  · exact h00

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in

theorem Q_S (g : ComplexSU2) (x : Fin 3 → ℂ) :
    Q (S g x) = star (g : Matrix (Fin 2) (Fin 2) ℂ) * Q x * g := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [Q, S, sphereMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_succ, Matrix.star_eq_conjTranspose,
      hopf_top00, hopf_top01] <;>
    apply Complex.ext <;>
    simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      ← Complex.ofReal_pow] <;> ring

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in

theorem compactSphereCoordinate_mul (k g : ComplexSU2) :
    compactSphereCoordinate (k * g) = S g (compactSphereCoordinate k) := by
  have hmul : ((k * g : ComplexSU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (k : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  funext i
  fin_cases i <;>
    simp [compactSphereCoordinate, S, sphereMatrix, hmul, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_succ,
      hopf_top00, hopf_top01, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;>
    apply Complex.ext <;>
    simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      ← Complex.ofReal_pow] <;> ring

theorem sphereMatrix_mul (g h : ComplexSU2) :
    sphereMatrix (g * h) = sphereMatrix h * sphereMatrix g := by
  apply Matrix.mulVec_injective
  funext x
  change S (g * h) x = (sphereMatrix h * sphereMatrix g).mulVec x
  rw [← Matrix.mulVec_mulVec]
  change S (g * h) x = S h (S g x)
  apply hopf_Q_injective
  rw [Q_S, Q_S, Q_S]
  have hmul : ((g * h : ComplexSU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [hmul, star_mul]
  simp only [Matrix.mul_assoc]

theorem sphereMatrix_one : sphereMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sphereMatrix]

def coefficientAction (g : ComplexSU2) : Polynomial →ₐ[ℂ] Polynomial :=
  MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (sphereMatrix g i j) * MvPolynomial.X j)

theorem coefficientAction_eval (g : ComplexSU2) (p : Polynomial) (x : Fin 3 → ℂ) :
    MvPolynomial.eval x (coefficientAction g p) = MvPolynomial.eval (S g x) p := by
  change MvPolynomial.aeval x (MvPolynomial.aeval _ p) = MvPolynomial.aeval _ p
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  simp [S, Matrix.mulVec, dotProduct]

theorem coefficientAction_one (p : Polynomial) : coefficientAction 1 p = p := by
  have h : coefficientAction 1 = AlgHom.id ℂ Polynomial := by
    ext i
    simp [coefficientAction, sphereMatrix_one, Matrix.one_apply]
  exact congrArg (fun f : Polynomial →ₐ[ℂ] Polynomial => f p) h

theorem coefficientAction_mul (g h : ComplexSU2) (p : Polynomial) :
    coefficientAction (g * h) p = coefficientAction g (coefficientAction h p) := by
  have hh : coefficientAction (g * h) = (coefficientAction g).comp (coefficientAction h) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [coefficientAction, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum,
      map_mul, MvPolynomial.aeval_C, sphereMatrix_mul, Matrix.mul_apply]
    simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc, ← MvPolynomial.C_mul,
      ← map_sum]
    simp only [MvPolynomial.algebraMap_eq, map_sum, Finset.sum_mul, ← MvPolynomial.C_mul]
    rw [Finset.sum_comm]
  exact congrArg (fun f : Polynomial →ₐ[ℂ] Polynomial => f p) hh

private theorem pderiv_coefficientAction (g : ComplexSU2)
    (p : MvPolynomial (Fin 3) ℂ) (j : Fin 3) :
    MvPolynomial.pderiv j (coefficientAction g p) =
      ∑ i, MvPolynomial.C (sphereMatrix g i j) * coefficientAction g (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [coefficientAction]
  | add p q ihp ihq =>
      simp only [map_add, ihp, ihq, mul_add, Finset.sum_add_distrib]
  | mul_X p i ih =>
      simp only [map_mul, coefficientAction, MvPolynomial.aeval_X]
      rw [MvPolynomial.pderiv_mul]
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        map_add, map_mul, map_sum, MvPolynomial.pderiv_C, zero_mul, zero_add]
      unfold coefficientAction at ih
      rw [ih]
      simp [Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib,
        Pi.single_apply, mul_add, mul_ite, mul_assoc, mul_comm, mul_left_comm]

private theorem polynomialLaplacian_coefficientAction (g : ComplexSU2)
    (hA : ∀ i k, ∑ j, sphereMatrix g i j * sphereMatrix g k j = if i = k then 1 else 0)
    (p : MvPolynomial (Fin 3) ℂ) :
    polynomialLaplacian (coefficientAction g p) = coefficientAction g (polynomialLaplacian p) := by
  classical
  simp only [polynomialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply,
    map_sum]
  change (∑ j, MvPolynomial.pderiv j (MvPolynomial.pderiv j (coefficientAction g p))) =
    ∑ j, coefficientAction g (MvPolynomial.pderiv j (MvPolynomial.pderiv j p))
  simp only [pderiv_coefficientAction, map_sum, MvPolynomial.pderiv_C_mul]
  simp only [pderiv_coefficientAction, Finset.mul_sum, ← mul_assoc, ← MvPolynomial.C_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum]
  simp_rw [hA]
  simp

private theorem coefficientAction_homogeneous (g : ComplexSU2)
    (p : MvPolynomial (Fin 3) ℂ) (ℓ : ℕ) (hp : p.IsHomogeneous ℓ) :
    (coefficientAction g p).IsHomogeneous ℓ := by
  unfold coefficientAction
  simpa using hp.aeval (fun i => ∑ j, MvPolynomial.C (sphereMatrix g i j) * MvPolynomial.X j)
    (fun i => MvPolynomial.IsHomogeneous.sum _ _ 1 (fun j _ =>
      MvPolynomial.isHomogeneous_C_mul_X _ _))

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

private theorem sphereMatrix_orthogonal (g : ComplexSU2) (i k : Fin 3) :
    ∑ j, sphereMatrix g i j * sphereMatrix g k j = if i = k then 1 else 0 := by
  let a := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  let b := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have h := su2_row_norm g
  fin_cases i <;> fin_cases k <;>
    simp [sphereMatrix, Fin.sum_univ_three, ← Complex.ofReal_mul,
      ← Complex.ofReal_add]
  all_goals norm_cast
  all_goals first | (solve | ring) | (calc
    _ = (a.re^2+a.im^2+b.re^2+b.im^2)^2 := by dsimp [a, b]; ring
    _ = _ := by rw [h]; norm_num)

theorem coefficientAction_mem (ℓ : ℕ) (g : ComplexSU2) (p : Harmonic ℓ) :
    coefficientAction g p ∈ harmonicPolynomials ℓ := by
  refine ⟨coefficientAction_homogeneous g p ℓ p.property.1, ?_⟩
  change polynomialLaplacian (coefficientAction g p) = 0
  rw [polynomialLaplacian_coefficientAction g (sphereMatrix_orthogonal g)]
  have hp : polynomialLaplacian p = 0 := p.property.2
  rw [hp, map_zero]

def harmonicRepresentation (ℓ : ℕ) : Representation ℂ ComplexSU2 (Harmonic ℓ) where
  toFun g :=
    { toFun p := ⟨coefficientAction g p, coefficientAction_mem ℓ g p⟩
      map_add' p q := Subtype.ext (map_add _ _ _)
      map_smul' c p := Subtype.ext (map_smul _ _ _) }
  map_one' := by
    apply LinearMap.ext
    intro p
    exact Subtype.ext (coefficientAction_one p)
  map_mul' g h := by
    apply LinearMap.ext
    intro p
    exact Subtype.ext (coefficientAction_mul g h p)

theorem harmonicRepresentation_restriction (ℓ : ℕ) (g k : ComplexSU2) (p : Harmonic ℓ) :
    polynomialCompactRestriction (harmonicRepresentation ℓ g p) k =
      polynomialCompactRestriction p (k * g) := by
  change MvPolynomial.eval (compactSphereCoordinate k) (coefficientAction g p) =
    MvPolynomial.eval (compactSphereCoordinate (k * g)) p
  rw [coefficientAction_eval, compactSphereCoordinate_mul]

instance harmonicFiniteDimensional (ℓ : ℕ) : FiniteDimensional ℂ (Harmonic ℓ) := by
  letI : Module.Finite ℂ ↥(MvPolynomial.homogeneousSubmodule (Fin 3) ℂ ℓ) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin 3) ℂ ℓ)
  exact Submodule.finiteDimensional_of_le inf_le_left

def harmonicCoordinates (ℓ : ℕ) :
    Harmonic ℓ ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ (Harmonic ℓ))) :=
  (Module.finBasis ℂ (Harmonic ℓ)).equivFun.trans
    (EuclideanSpace.equiv _ ℂ).toLinearEquiv.symm

instance harmonicNormedAddCommGroup (ℓ : ℕ) : NormedAddCommGroup (Harmonic ℓ) :=
  NormedAddCommGroup.induced _ _ (harmonicCoordinates ℓ).toLinearMap
    (harmonicCoordinates ℓ).injective
instance harmonicNormedSpace (ℓ : ℕ) : NormedSpace ℂ (Harmonic ℓ) :=
  NormedSpace.induced ℂ _ _ (harmonicCoordinates ℓ).toLinearMap

def harmonicContRepresentation (ℓ : ℕ) : ContRepresentation ℂ ComplexSU2 (Harmonic ℓ) where
  toMonoidHom :=
    { toFun g := LinearMap.toContinuousLinearMap (harmonicRepresentation ℓ g)
      map_one' := by
        apply ContinuousLinearMap.ext
        intro p
        exact congrArg (fun f : Module.End ℂ (Harmonic ℓ) => f p)
          (harmonicRepresentation ℓ).map_one
      map_mul' g h := by
        apply ContinuousLinearMap.ext
        intro p
        exact congrArg (fun f : Module.End ℂ (Harmonic ℓ) => f p)
          ((harmonicRepresentation ℓ).map_mul g h) }

private theorem sphereMatrix_entry_continuous (i j : Fin 3) :
    Continuous (fun g : ComplexSU2 => sphereMatrix g i j) := by
  have h (i j : Fin 2) : Continuous (fun g : ComplexSU2 =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hr (i j : Fin 2) := Complex.continuous_re.comp (h i j)
  have hi (i j : Fin 2) := Complex.continuous_im.comp (h i j)
  fin_cases i <;> fin_cases j <;> dsimp [sphereMatrix]
  all_goals fun_prop

private theorem coefficientAction_coeff_continuous (p : Polynomial)
    (d : Fin 3 →₀ ℕ) :
    Continuous (fun g : ComplexSU2 => (coefficientAction g p).coeff d) := by
  classical
  induction p using MvPolynomial.induction_on generalizing d with
  | C c => simpa [coefficientAction] using
      (continuous_const : Continuous (fun _ : ComplexSU2 => (MvPolynomial.C c).coeff d))
  | add p q hp hq =>
      simp only [map_add, MvPolynomial.coeff_add]
      exact (hp d).add (hq d)
  | mul_X p i hp =>
      simp only [map_mul, coefficientAction, MvPolynomial.aeval_X,
        Finset.mul_sum, MvPolynomial.coeff_sum]
      apply continuous_finsetSum
      intro j hj
      simp only [mul_left_comm (MvPolynomial.aeval _ p), MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_mul_X']
      split_ifs
      · exact (sphereMatrix_entry_continuous i j).mul (hp _)
      · simp only [mul_zero]
        exact continuous_const

def harmonicCoefficientMap (ℓ : ℕ) :
    Harmonic ℓ →ₗ[ℂ] ((Fin 3 →₀ ℕ) → ℂ) :=
  LinearMap.pi (fun d => (MvPolynomial.lcoeff ℂ d).comp (harmonicPolynomials ℓ).subtype)

theorem harmonicContRepresentation_continuous (ℓ : ℕ) :
    Continuous (harmonicContRepresentation ℓ) := by
  rw [continuous_clm_apply]
  intro p
  have hinj : Function.Injective (harmonicCoefficientMap ℓ) := by
    intro a b h
    apply Subtype.ext
    apply MvPolynomial.ext
    intro d
    exact congrFun h d
  have he := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  apply he.isEmbedding.isInducing.continuous_iff.mpr
  apply continuous_pi
  intro d
  exact coefficientAction_coeff_continuous p d

def triangle (n : ℕ) (f : ℤ → ℂ) :=
  ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n - a + 1), f ((a : ℤ) - b)
private theorem triangle_border (n : ℕ) (f : ℤ → ℂ) :
    triangle (n + 2) f = (∑ a ∈ Finset.range (n + 3), f a) +
      (∑ b ∈ Finset.range (n + 2), f (-(b : ℤ) - 1)) + triangle n f := by
  unfold triangle
  rw [show n + 2 + 1 = (n + 2) + 1 by omega, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_sub, Nat.sub_zero]
  have h (a : ℕ) (ha : a ∈ Finset.range (n + 2)) :
      (∑ b ∈ Finset.range (n + 2 - (a + 1) + 1), f ((↑(a + 1) : ℤ) - b)) =
        f (a + 1) + ∑ b ∈ Finset.range (n + 1 - a), f ((a : ℤ) - b) := by
    have ha' := Finset.mem_range.mp ha
    rw [show n + 2 - (a + 1) + 1 = (n + 1 - a) + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, sub_zero]
    simp_rw [show ∀ b : ℕ, ((a : ℤ) + 1 - (b + 1)) = (a : ℤ) - b by intro b; push_cast; ring]
    simp [add_comm]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  have hinter : (∑ a ∈ Finset.range (n + 2), ∑ b ∈ Finset.range (n + 1 - a), f ((a : ℤ) - b)) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n - a + 1), f ((a : ℤ) - b) := by
    rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ]
    simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := Finset.mem_range.mp ha
    rw [show n + 1 - a = n - a + 1 by omega]
  rw [hinter]
  rw [Finset.sum_range_succ' (f := fun a : ℕ => f (a : ℤ)) (n := n + 2)]
  rw [Finset.sum_range_succ' (f := fun b : ℕ => f (-(b : ℤ))) (n := n + 2)]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, neg_zero, neg_add, sub_eq_add_neg]
  ring
private theorem border_string (n : ℕ) (f : ℤ → ℂ) :
    (∑ a ∈ Finset.range (n + 1), f a) +
      (∑ b ∈ Finset.range n, f (-(b : ℤ) - 1)) =
      ∑ i ∈ Finset.range (2 * n + 1), f ((i : ℤ) - n) := by
  have hpos : (∑ a ∈ Finset.range (n + 1), f a) =
      ∑ a ∈ Finset.range (n + 1), f (((n + a : ℕ) : ℤ) - n) := by
    simp
  have hneg : (∑ b ∈ Finset.range n, f (-(b : ℤ) - 1)) =
      ∑ b ∈ Finset.range n, f ((b : ℤ) - n) := by
    rw [← Finset.sum_range_reflect (fun b : ℕ => f ((b : ℤ) - n)) n]
    apply Finset.sum_congr rfl
    intro b hb
    have hb' := Finset.mem_range.mp hb
    congr 1
    omega
  rw [hpos, hneg, add_comm]
  rw [show 2 * n + 1 = n + (n + 1) by omega]
  exact (Finset.sum_range_add (fun i : ℕ => f ((i : ℤ) - n)) n (n + 1)).symm
private theorem triangle_low (f : ℤ → ℂ) :
    triangle 0 f = ∑ i ∈ Finset.range 1, f ((i : ℤ) - 0) := by
  simp [triangle]
private theorem triangle_one (f : ℤ → ℂ) :
    triangle 1 f = ∑ i ∈ Finset.range 3, f ((i : ℤ) - 1) := by
  simp [triangle, Finset.sum_range_succ]
  ring
private theorem raw_harmonic_eq (n : ℕ) :
    HomogeneousRaw.harmonicRepresentation n = harmonicRepresentation n := by
  ext g p : 2
  apply Subtype.ext
  rfl
private theorem raw_character_torus (n : ℕ) (z : Circle) :
    (HomogeneousRaw.harmonicRepresentation n).character (TauCeti.SU2.torusHom z) =
      (TauCeti.SU2.symPower (2 * n)).character (TauCeti.SU2.torusHom z) := by
  have hh (m : ℕ) : (HomogeneousRaw.homogeneousRepresentation m).character (TauCeti.SU2.torusHom z) =
      triangle m (fun i => (z : ℂ) ^ (2 * i)) := HomogeneousRaw.homogeneous_torus_trace m z
  have hs (m : ℕ) : (TauCeti.SU2.symPower (2 * m)).character (TauCeti.SU2.torusHom z) =
      ∑ i ∈ Finset.range (2 * m + 1), (z : ℂ) ^ (2 * ((i : ℤ) - m)) := by
    rw [TauCeti.SU2.character_symPower_torusHom_zpow]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    push_cast
    ring
  by_cases hn : n ≤ 1
  · interval_cases n
    · rw [← HomogeneousRaw.homogeneous_character_zero, hh, hs]
      exact triangle_low _
    · rw [← HomogeneousRaw.homogeneous_character_one, hh, hs]
      exact triangle_one _
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hrec := HomogeneousRaw.homogeneous_character_recurrence m (TauCeti.SU2.torusHom z)
    rw [hh, hh, triangle_border] at hrec
    rw [show m + 3 = (m + 2) + 1 by omega,
      border_string (m + 2) (fun i => (z : ℂ) ^ (2 * i)), ← hs] at hrec
    linear_combination -hrec

theorem harmonic_character (ℓ : ℕ) (g : ComplexSU2) :
    (harmonicRepresentation ℓ).character g = (TauCeti.SU2.symPower (2 * ℓ)).character g := by
  obtain ⟨z, hz⟩ := TauCeti.SU2.exists_isConj_torusHom g
  obtain ⟨a, ha⟩ := isConj_iff.mp hz
  have h := raw_character_torus ℓ z
  rw [raw_harmonic_eq, ← ha, Representation.char_conj, Representation.char_conj] at h
  exact h

theorem harmonic_equiv_symPower (ℓ : ℕ) :
    Nonempty ((harmonicRepresentation ℓ).Equiv (TauCeti.SU2.symPower (2 * ℓ))) := by
  open TauCeti in
    let e := (harmonicCoordinates ℓ).toContinuousLinearEquiv
    let ρ := ContRepresentation.congr e (harmonicContRepresentation ℓ)
    have hρ : Continuous ρ := ContRepresentation.continuous_congr e
      (harmonicContRepresentation_continuous ℓ)
    let s := SU2.symPowerModel (2 * ℓ)
    have hs : Continuous s := SU2.continuous_symPowerModel _
    obtain ⟨a, ha⟩ := _root_.ContRepresentation.exists_isUnitary_congr s hs
    let π := ContRepresentation.congr a s
    have hπ : Continuous π := ContRepresentation.continuous_congr a hs
    have hi : Representation.IsIrreducible π.toRepresentation :=
      ContRepresentation.isIrreducible_congr a (SU2.isIrreducible_symPowerModel _)
    let Eρ : (harmonicRepresentation ℓ).Equiv ρ.toRepresentation :=
      Representation.Equiv.mk e.toLinearEquiv (fun g => by
        apply LinearMap.ext
        intro p
        change e (harmonicRepresentation ℓ g p) = ρ g (e p)
        simp only [ρ, ContRepresentation.congr_apply, ContinuousLinearEquiv.symm_apply_apply]
        rfl)
    let Eπ : (SU2.symPower (2 * ℓ)).Equiv π.toRepresentation :=
      (SU2.symPowerModelEquiv _).trans (Representation.Equiv.mk a.toLinearEquiv (fun g => by
        apply LinearMap.ext
        intro p
        change a (s g p) = π g (a p)
        simp only [π, ContRepresentation.congr_apply, ContinuousLinearEquiv.symm_apply_apply]))
    have hc : ρ.character hρ = π.character hπ := by
      ext g
      simp only [_root_.ContRepresentation.coe_character]
      rw [← Representation.char_iso Eρ, ← Representation.char_iso Eπ]
      exact harmonic_character ℓ g
    have hd : Module.finrank ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℂ (Harmonic ℓ)))) =
        Module.finrank ℂ (EuclideanSpace ℂ (Fin (2 * ℓ + 1))) := by
      have := congrArg (fun f : ComplexSU2 → ℂ => f 1)
        (congrArg DFunLike.coe hc)
      simp only [_root_.ContRepresentation.coe_character, Representation.char_one] at this
      exact_mod_cast this
    by_contra hn
    have hz : ∀ f : ContIntertwiningMap ρ π, f.toContinuousLinearMap = 0 := by
      intro f
      letI : Representation.IsIrreducible π.toRepresentation := hi
      rcases Representation.IsIrreducible.surjective_or_eq_zero f.toIntertwiningMap with hf | hf
      · have hb : Function.Bijective f.toIntertwiningMap :=
          ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hf, hf⟩
        exact (hn ⟨Eρ.trans ((f.toIntertwiningMap.ofBijective hb).trans Eπ.symm)⟩).elim
      · exact congrArg (fun f : ρ.toRepresentation.IntertwiningMap π.toRepresentation =>
          LinearMap.toContinuousLinearMap f.toLinearMap) hf
    have hzero := _root_.ContRepresentation.character_orthonormal_distinct π hπ ρ hρ ha hz
    have hself := _root_.ContRepresentation.character_orthonormal_self π hπ ha hi
    have hclp : ρ.characterLp hρ = π.characterLp hπ := by
      rw [_root_.ContRepresentation.characterLp_def, _root_.ContRepresentation.characterLp_def, hc]
    rw [hclp, hself] at hzero
    exact one_ne_zero hzero

end DedekindZetaZeroFree.HarmonicVendor

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.PositiveIntertwinerConvergence
section







namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory
open scoped BigOperators
open Filter Asymptotics

private lemma transition_norm (f : PrincipalSeries positiveParameter) (x : ℂ)
    (hx : 1 ≤ ‖x‖) :
    ‖openCoordinate f x‖ = ‖x‖ ^ (-(8 / 3 : ℝ)) * ‖infinityCoordinate f x⁻¹‖ := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx; norm_num at hx
  have h := coordinate_transition positiveParameter f x⁻¹ (inv_ne_zero hx0)
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hw : transitionWeight positiveParameter x⁻¹ = ‖x‖ ^ (8 / 3 : ℝ) := by
    simp only [transitionWeight, positiveParameter, norm_inv]
    norm_num
    rw [Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _)]
    norm_num
  rw [inv_inv, hw] at h
  have hn := congrArg norm h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hxp _)] at hn
  have hr : ‖x‖ ^ (-(8 / 3 : ℝ)) * ‖x‖ ^ (8 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hxp]; norm_num
  rw [hn, ← mul_assoc, hr, one_mul]

private lemma tail_bigO (f : PrincipalSeries positiveParameter) :
    openCoordinate f =O[cocompact ℂ] (fun x : ℂ => (1 + ‖x‖) ^ (-(8 / 3 : ℝ))) := by
  have hcont : Continuous (infinityCoordinate f) := f.property.2.2.continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont.continuousOn
  refine isBigO_iff.mpr ⟨max C 0 * (2 : ℝ) ^ (8 / 3 : ℝ), ?_⟩
  have hev : ∀ᶠ x : ℂ in cocompact ℂ, 1 ≤ ‖x‖ := by
    filter_upwards [(isCompact_closedBall (0 : ℂ) 1).compl_mem_cocompact] with x hx
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  filter_upwards [hev] with x hx
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx; norm_num at hx
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hxi : x⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp only [Metric.mem_closedBall, dist_zero_right, norm_inv]
    exact inv_le_one_of_one_le₀ hx
  have hi := (hC x⁻¹ hxi).trans (le_max_left C 0)
  have hp : ‖x‖ ^ (-(8 / 3 : ℝ)) ≤
      (2 : ℝ) ^ (8 / 3 : ℝ) * (1 + ‖x‖) ^ (-(8 / 3 : ℝ)) := by
    have ht : (1 + ‖x‖) / 2 ≤ ‖x‖ := by linarith
    have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 + ‖x‖) / 2) ht
      (by norm_num : -(8 / 3 : ℝ) ≤ 0)
    rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at h
    simpa only [mul_comm] using h
  rw [transition_norm f x hx]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc
    _ ≤ ‖x‖ ^ (-(8 / 3 : ℝ)) * max C 0 := mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ ((2 : ℝ) ^ (8 / 3 : ℝ) * (1 + ‖x‖) ^ (-(8 / 3 : ℝ))) * max C 0 :=
      mul_le_mul_of_nonneg_right hp (le_max_right C 0)
    _ = _ := by ring

theorem positive_intertwiner_integrable (β : ℂˣ)
    (f : PrincipalSeries positiveParameter) (g : ComplexGL2) :
    Integrable (fun x : ℂ => f (weyl * upperUnipotent x * g)) (characterHaar β) := by
  letI := characterHaar_isAddHaarMeasure β
  let F := rightTranslate positiveParameter g f
  change Integrable (openCoordinate F) (characterHaar β)
  have hcont : Continuous (openCoordinate F) := F.property.2.1.continuous
  apply hcont.locallyIntegrable.integrable_of_isBigO_cocompact (tail_bigO F)
  apply (integrable_iff_integrableAtFilter_cocompact.mp ?_).1
  exact integrable_one_add_norm (by norm_num [Complex.finrank_real_complex])
end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.PositiveIntertwinerSmoothness
section







section
namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum.OpenSmoothness
open scoped ContDiff

theorem compact_family_spatial_jets_bounded
    (G : ℂ × ℂ → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (n : ℕ) (z : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall (0 : ℂ) 1,
      ∀ w ∈ Metric.closedBall z 1,
        ‖iteratedFDeriv ℝ n (fun v : ℂ => G (x, v)) w‖ ≤ C := by
  have hj : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℂ =>
      iteratedFDeriv ℝ n (fun v : ℂ => G (p.1, v)) p.2) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    induction n generalizing p with
    | zero =>
      simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
        (continuousMultilinearCurryFin0 ℝ ℂ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp p hG.contDiffAt
    | succ n ih =>
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℂ × ℂ => fderiv ℝ
          (iteratedFDeriv ℝ n (fun v : ℂ => G (p.1, v))) p.2) p := by
        exact ((ih (p.1,p.2)).comp (p,p.2)
          (contDiffAt_fst.fst.prodMk contDiffAt_snd)).fderiv
          (m := (⊤ : ℕ∞)) contDiffAt_snd (by simp)
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => ℂ) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp p hd
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_closedBall z 1)).exists_bound_of_continuousOn hj.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx w hw
  exact (hC (x,w) ⟨hx,hw⟩).trans (le_max_left _ _)

end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum.OpenSmoothness

end

section
namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum.OpenSmoothness
open scoped ContDiff

theorem weighted_inverse_translate_spatial_jets_bounded
    (u : ℂ → ℂ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (a : ℝ) (n : ℕ) (z : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ (Metric.closedBall (0 : ℂ) 1)ᶜ,
      ∀ w ∈ Metric.closedBall z 1,
        ‖iteratedFDeriv ℝ n (fun v : ℂ =>
          ((‖x‖ ^ a : ℝ) : ℂ) * u (v + x⁻¹)) w‖ ≤ C * ‖x‖ ^ a := by
  have hj : Continuous (iteratedFDeriv ℝ n u) :=
    hu.continuous_iteratedFDeriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_closedBall z 2).exists_bound_of_continuousOn
    hj.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx w hw
  have hxnorm : 1 ≤ ‖x‖ := by
    exact le_of_lt (show 1 < ‖x‖ by simpa using hx)
  have hxinv : ‖x⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hxnorm
  have hw' : w + x⁻¹ ∈ Metric.closedBall z 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hwbound : ‖w - z‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    calc
      ‖w + x⁻¹ - z‖ = ‖(w - z) + x⁻¹‖ := by congr 1; abel
      _ ≤ ‖w - z‖ + ‖x⁻¹‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have hs : ContDiffAt ℝ n (fun v : ℂ => u (v + x⁻¹)) w :=
    (hu.comp (contDiff_id.add contDiff_const)).contDiffAt.of_le (by simp)
  have he := iteratedFDeriv_const_smul_apply' (a := (‖x‖ ^ a : ℝ)) hs
  simp only [Complex.real_smul] at he
  rw [he, norm_smul, iteratedFDeriv_comp_add_right]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) a)]
  exact (mul_le_mul_of_nonneg_left ((hC _ hw').trans (le_max_left C 0))
    (Real.rpow_nonneg (norm_nonneg x) a)).trans_eq (mul_comm _ _)

end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum.OpenSmoothness

end

section
namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum.OpenSmoothness
open MeasureTheory Filter
open scoped Topology

theorem local_majorant_of_finite_piece_and_integrable_tail
    {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedAddCommGroup F] (μ : Measure X) (K : Set X)
    (hK : MeasurableSet K) (hfinite : μ K < ⊤)
    (J : E → X → F) (b : X → ℝ) (hb : IntegrableOn b Kᶜ μ)
    (z : E) (C₀ C₁ : ℝ)
    (hcompact : ∀ x ∈ K, ∀ w ∈ Metric.closedBall z 1, ‖J w x‖ ≤ C₀)
    (htail : ∀ x ∈ Kᶜ, ∀ w ∈ Metric.closedBall z 1, ‖J w x‖ ≤ C₁ * b x) :
    ∃ (s : Set E) (B : X → ℝ), s ∈ nhds z ∧ Integrable B μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ s, ‖J w x‖ ≤ B x := by
  classical
  let B : X → ℝ := K.indicator (fun _ => C₀) + Kᶜ.indicator (fun x => C₁ * b x)
  have hi₀ : Integrable (K.indicator (fun _ : X => C₀)) μ := by
    exact (integrableOn_const (ne_of_lt hfinite)).integrable_indicator hK
  have hi₁ : Integrable (Kᶜ.indicator (fun x => C₁ * b x)) μ := by
    exact (integrable_indicator_iff hK.compl).mpr (hb.const_mul C₁)
  refine ⟨Metric.closedBall z 1, B, Metric.closedBall_mem_nhds z (by norm_num),
    hi₀.add hi₁, Filter.Eventually.of_forall ?_⟩
  intro x w hw
  by_cases hx : x ∈ K
  · simpa [B, Set.indicator_of_mem hx, Set.indicator_of_notMem (show x ∉ Kᶜ by simpa)] using
      hcompact x hx w hw
  · simpa [B, Set.indicator_of_notMem hx, Set.indicator_of_mem (show x ∈ Kᶜ by simpa)] using
      htail x hx w hw

end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum.OpenSmoothness

end

section
namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum
open MeasureTheory Filter
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false in

theorem integral_contDiff_of_locally_dominated_jets
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (F : E → X → ℂ)
    (hsmooth : ∀ x, ContDiff ℝ (⊤ : ℕ∞) (fun u => F u x))
    (hmeas : ∀ n : ℕ, ∀ u : E,
      AEStronglyMeasurable (fun x => iteratedFDeriv ℝ n (fun v => F v x) u) μ)
    (hbound : ∀ n : ℕ, ∀ u : E, ∃ (s : Set E) (b : X → ℝ),
      s ∈ nhds u ∧ Integrable b μ ∧
        ∀ᵐ x ∂μ, ∀ v ∈ s, ‖iteratedFDeriv ℝ n (fun w => F w x) v‖ ≤ b x) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u => ∫ x, F u x ∂μ) ∧
      ∀ n : ℕ, ∀ u : E,
        iteratedFDeriv ℝ n (fun v => ∫ x, F v x ∂μ) u =
          ∫ x, iteratedFDeriv ℝ n (fun v => F v x) u ∂μ := by
  have hint (n : ℕ) (u : E) :
      Integrable (fun x => iteratedFDeriv ℝ n (fun v => F v x) u) μ := by
    obtain ⟨s, b, hs, hb, h⟩ := hbound n u
    exact hb.mono' (hmeas n u) (h.mono fun x hx => hx u (mem_of_mem_nhds hs))
  let A (n : ℕ) (u : E) := ∫ x, iteratedFDeriv ℝ n (fun v => F v x) u ∂μ
  have hd (n : ℕ) (u : E) : HasFDerivAt (A n)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ) (A (n + 1) u)) u := by
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ
    obtain ⟨s, b, hs, hb, h⟩ := hbound (n + 1) u
    have hf'm : AEStronglyMeasurable (fun x =>
        fderiv ℝ (iteratedFDeriv ℝ n (fun v => F v x)) u) μ := by
      exact L.continuous.comp_aestronglyMeasurable (hmeas (n + 1) u)
    have hh := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun v x => iteratedFDeriv ℝ n (fun w => F w x) v)
      (F' := fun v x => fderiv ℝ (iteratedFDeriv ℝ n (fun w => F w x)) v)
      hs (Eventually.of_forall (hmeas n)) (hint n u) hf'm
      (h.mono fun x hx v hv => by
        change ‖L (iteratedFDeriv ℝ (n + 1) (fun w => F w x) v)‖ ≤ b x
        rw [L.norm_map]
        exact hx v hv) hb
      (Eventually.of_forall fun x v _ =>
        ((hsmooth x).differentiable_iteratedFDeriv (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) v).hasFDerivAt)
    have heq : (∫ x, fderiv ℝ (iteratedFDeriv ℝ n (fun v => F v x)) u ∂μ) =
        L (A (n + 1) u) := by
      letI : TopologicalSpace (E [×(n + 1)]→L[ℝ] ℂ) :=
        (inferInstance : NormedAddCommGroup (E [×(n + 1)]→L[ℝ] ℂ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      letI : TopologicalSpace (E →L[ℝ] E [×n]→L[ℝ] ℂ) :=
        (inferInstance : NormedAddCommGroup (E →L[ℝ] E [×n]→L[ℝ] ℂ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      let Lc : (E [×(n + 1)]→L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] E [×n]→L[ℝ] ℂ) :=
        { toLinearMap := L.toLinearEquiv.toLinearMap
          cont := by convert L.continuous using 1 }
      exact @ContinuousLinearMap.integral_comp_comm X (E [×(n + 1)]→L[ℝ] ℂ)
        (E →L[ℝ] E [×n]→L[ℝ] ℂ) _ μ ℝ _ _ _ _ _ _ _ _ _ Lc _ (hint (n + 1) u)
    rw [heq] at hh
    exact hh
  have heq (n : ℕ) : iteratedFDeriv ℝ n (fun u => ∫ x, F u x ∂μ) = A n := by
    induction n with
    | zero =>
      funext u
      simpa [A, iteratedFDeriv_zero_eq_comp, Function.comp_apply] using
        ((continuousMultilinearCurryFin0 ℝ E ℂ).symm.toContinuousLinearEquiv.integral_comp_comm (μ := μ) (F u)).symm
    | succ n ih =>
      funext u
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, (hd n u).fderiv]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ).symm_apply_apply _
  refine ⟨contDiff_of_differentiable_iteratedFDeriv (fun n _ => ?_), fun n u => congrFun (heq n) u⟩
  rw [heq n]
  exact fun u => (hd n u).differentiableAt
end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum

namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory
open scoped Matrix.Norms.Elementwise ContDiff
lemma positive_open_integrand_joint_contDiff (f : PrincipalSeries positiveParameter) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℂ =>
      f (weyl * upperUnipotent p.1 * (weyl * upperUnipotent p.2))) := by
  have hf := ((principalSeries_mem_iff positiveParameter f).mp f.property).2
  let g : ℂ × ℂ → ComplexGL2 := fun p => weyl * upperUnipotent p.1 * (weyl * upperUnipotent p.2)
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℂ =>
      (g p : Matrix (Fin 2) (Fin 2) ℂ)) := by
    dsimp [g]
    unfold upperUnipotent
    change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℂ =>
      (weyl : Matrix (Fin 2) (Fin 2) ℂ) * !![1, p.1; 0, 1] *
        ((weyl : Matrix (Fin 2) (Fin 2) ℂ) * !![1, p.2; 0, 1]))
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
  have h := hf.comp (s := Set.univ) hg.contDiffOn (fun p _ => Matrix.GeneralLinearGroup.det_ne_zero (g p))
  rw [contDiffOn_univ] at h
  convert h using 1
  funext p
  dsimp [matrixFunction]
  rw [dif_pos (Matrix.GeneralLinearGroup.det_ne_zero (g p))]
  apply congrArg (f : ComplexGL2 → ℂ)
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl
end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum

namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory Filter
open scoped ContDiff Topology
lemma positive_open_integrand_jets_contDiff (f : PrincipalSeries positiveParameter) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℂ => iteratedFDeriv ℝ n
      (fun z => f (weyl * upperUnipotent p.1 * (weyl * upperUnipotent z))) p.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  induction n generalizing p with
  | zero =>
    simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      (continuousMultilinearCurryFin0 ℝ ℂ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp p
        (positive_open_integrand_joint_contDiff f).contDiffAt
  | succ n ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℂ × ℂ => fderiv ℝ
        (iteratedFDeriv ℝ n (fun z => f (weyl * upperUnipotent p.1 * (weyl * upperUnipotent z)))) p.2) p := by
      exact ((ih (p.1,p.2)).comp (p,p.2)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)).fderiv
        (m := (⊤ : ℕ∞)) contDiffAt_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => ℂ) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp p hd

lemma positive_open_integrand_jets_measurable (β : ℂˣ) (f : PrincipalSeries positiveParameter)
    (n : ℕ) (z : ℂ) : AEStronglyMeasurable (fun x : ℂ => iteratedFDeriv ℝ n
      (fun z => f (weyl * upperUnipotent x * (weyl * upperUnipotent z))) z) (characterHaar β) := by
  exact ((positive_open_integrand_jets_contDiff f n).continuous.comp
    (continuous_id.prodMk continuous_const)).aestronglyMeasurable

set_option backward.isDefEq.respectTransparency false in
lemma positive_open_contDiff_of_jet_bounds (β : ℂˣ) (f : PrincipalSeries positiveParameter)
    (hbound : ∀ n : ℕ, ∀ z : ℂ, ∃ (s : Set ℂ) (b : ℂ → ℝ),
      s ∈ nhds z ∧ Integrable b (characterHaar β) ∧
        ∀ᵐ x ∂characterHaar β, ∀ w ∈ s,
          ‖iteratedFDeriv ℝ n (fun v =>
            f (weyl * upperUnipotent x * (weyl * upperUnipotent v))) w‖ ≤ b x) :
    ContDiff ℝ (⊤ : ℕ∞) (openCoordinate (fun g : ComplexGL2 =>
      ∫ x : ℂ, f (weyl * upperUnipotent x * g) ∂characterHaar β)) := by
  have hs (x : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ =>
      f (weyl * upperUnipotent x * (weyl * upperUnipotent z))) := by
    have he : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => (x, z)) :=
      contDiff_const.prodMk contDiff_id
    have hh := (positive_open_integrand_joint_contDiff f).comp he
    exact hh
  exact (integral_contDiff_of_locally_dominated_jets (characterHaar β)
    (fun z x => f (weyl * upperUnipotent x * (weyl * upperUnipotent z))) hs
    (positive_open_integrand_jets_measurable β f) hbound).1

open scoped Matrix.Norms.Elementwise

private lemma intertwiner_open_matrix_identity (x z : ℂ) (hx : x ≠ 0) :
  weyl * upperUnipotent x * (weyl * upperUnipotent z) =
    upperTriangular (Units.mk0 (-x⁻¹) (neg_ne_zero.mpr (inv_ne_zero hx))) (Units.mk0 x hx) 1 *
      (weyl * upperUnipotent (z+x⁻¹)) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperTriangular, weyl, upperUnipotent, Matrix.mul_apply, Fin.sum_univ_two,
      hx, mul_add, mul_assoc, add_comm]

lemma intertwiner_open_integrand_eq (s : ℝ) (f : PrincipalSeries s) (x z : ℂ) (hx : x ≠ 0) :
    f (weyl * upperUnipotent x * (weyl * upperUnipotent z)) =
      ((‖x‖ ^ (-2 * (1 + 2*s)) : ℝ) : ℂ) * openCoordinate f (z+x⁻¹) := by
  rw [intertwiner_open_matrix_identity x z hx, f.property.1]
  congr 1
  simp only [inductionWeight, complexAbs, Units.val_mk0, norm_div, norm_neg, norm_inv]
  have hi : ‖x‖⁻¹ / ‖x‖ = (‖x‖ ^ 2)⁻¹ := by
    simp [div_eq_mul_inv, pow_two, mul_inv]
  simp only [Real.rpow_eq_pow]
  rw [hi, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
    ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast_mul (norm_nonneg _)]
  congr 1
  ring

lemma intertwiner_tail_weight_integrable (β : ℂˣ) :
    IntegrableOn (fun x : ℂ => ‖x‖ ^ (-(8/3 : ℝ)))
      (Metric.closedBall (0 : ℂ) 1)ᶜ (characterHaar β) := by
  letI := characterHaar_isAddHaarMeasure β
  have hi : Integrable (fun x : ℂ => (1+‖x‖) ^ (-(8/3 : ℝ))) (characterHaar β) :=
    integrable_one_add_norm (by norm_num [Complex.finrank_real_complex])
  apply (hi.mul_const ((2 : ℝ) ^ (8/3 : ℝ))).integrableOn.mono'
  · exact (by fun_prop : Measurable (fun x : ℂ => ‖x‖ ^ (-(8/3 : ℝ)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (Metric.isClosed_closedBall.measurableSet.compl)] with x hx
    have hx : 1 ≤ ‖x‖ := by
      simpa only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using (le_of_lt (show 1 < ‖x‖ by simpa using hx))
    have ht : (1+‖x‖)/2 ≤ ‖x‖ := by linarith
    have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1+‖x‖)/2) ht
      (by norm_num : -(8/3 : ℝ) ≤ 0)
    rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)] using h

theorem positive_intertwiner_openCoordinate_contDiff (β : ℂˣ)
    (f : PrincipalSeries positiveParameter) :
    ContDiff ℝ (⊤ : ℕ∞) (openCoordinate (fun g : ComplexGL2 =>
      ∫ x : ℂ, f (weyl * upperUnipotent x * g) ∂characterHaar β)) := by
  apply positive_open_contDiff_of_jet_bounds β f
  intro n z
  let G : ℂ × ℂ → ℂ := fun p =>
    f (weyl * upperUnipotent p.1 * (weyl * upperUnipotent p.2))
  obtain ⟨C₀, hC₀, hcompact⟩ :=
    OpenSmoothness.compact_family_spatial_jets_bounded G
      (positive_open_integrand_joint_contDiff f) n z
  obtain ⟨C₁, hC₁, htranslate⟩ :=
    OpenSmoothness.weighted_inverse_translate_spatial_jets_bounded
      (openCoordinate f) f.property.2.1 (-(8 / 3 : ℝ)) n z
  have htail : ∀ x ∈ (Metric.closedBall (0 : ℂ) 1)ᶜ,
      ∀ w ∈ Metric.closedBall z 1,
        ‖iteratedFDeriv ℝ n (fun v =>
          f (weyl * upperUnipotent x * (weyl * upperUnipotent v))) w‖ ≤
            C₁ * ‖x‖ ^ (-(8 / 3 : ℝ)) := by
    intro x hx w hw
    have hx0 : x ≠ 0 := by
      intro h
      subst x
      simp at hx
    have he : (fun v => f (weyl * upperUnipotent x * (weyl * upperUnipotent v))) =
        (fun v => ((‖x‖ ^ (-(8 / 3 : ℝ)) : ℝ) : ℂ) *
          openCoordinate f (v + x⁻¹)) := by
      funext v
      have ha : -2 * (1 + 2 * positiveParameter) = -(8 / 3 : ℝ) := by
        norm_num [positiveParameter]
      simpa only [ha] using
        intertwiner_open_integrand_eq positiveParameter f x v hx0
    rw [he]
    exact htranslate x hx w hw
  letI := characterHaar_isAddHaarMeasure β

  exact OpenSmoothness.local_majorant_of_finite_piece_and_integrable_tail
    (characterHaar β) (Metric.closedBall (0 : ℂ) 1)
    Metric.isClosed_closedBall.measurableSet
    ((isCompact_closedBall (0 : ℂ) 1).measure_lt_top)
    (fun w x => iteratedFDeriv ℝ n (fun v =>
      f (weyl * upperUnipotent x * (weyl * upperUnipotent v))) w)
    (fun x => ‖x‖ ^ (-(8 / 3 : ℝ))) (intertwiner_tail_weight_integrable β)
    z C₀ C₁ hcompact htail

end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Compact.CompactCharacterProjectors
section










namespace DedekindZetaZeroFree.CompactProjectors

open MeasureTheory
open scoped InnerProductSpace

attribute [local instance] Classical.propDecidable

variable {K H E F : Type*}

def IsStable [Monoid K] [AddCommGroup H] [Module ℂ H]
    (ρ : Representation ℂ K H) (C : Submodule ℂ H) : Prop :=
  ∀ (k : K) (x : H), x ∈ C → ρ k x ∈ C

end DedekindZetaZeroFree.CompactProjectors

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Restriction.ChangeOfGroup
section




/-
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Rep/ChangeOfGroup.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
-/



public noncomputable section

universe u uG uH uK uL uV uW uU

namespace Representation

section Monoid

variable {R : Type u} {G : Type uG} {H : Type uH} {K : Type uK}
  {V : Type uV} {W : Type uW} {U : Type uU}
  [Semiring R] [Monoid G] [Monoid H] [Monoid K]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid U] [Module R U]

instance isTrivial_comp (σ : Representation R H W) [σ.IsTrivial] (f : G →* H) :
    Representation.IsTrivial (σ.comp f) :=
  ⟨fun g ↦ IsTrivial.out (f g)⟩

end Monoid

section Norm

variable {R : Type u} {G : Type uG} {H : Type uH} {V : Type uV} {W : Type uW}
  [Semiring R] [Group G] [Group H] [Fintype G] [Fintype H]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

theorem IsIntertwiningMap.comp_norm {ρ : Representation R G V} {σ : Representation R H W}
    {e : G ≃* H} {φ : V →ₗ[R] W} (hφ : ρ.IsIntertwiningMap (σ.comp (e : G →* H)) φ) :
    φ ∘ₗ ρ.norm = σ.norm ∘ₗ φ := by
  ext x
  simpa [Representation.norm] using
    Fintype.sum_equiv e.toEquiv (fun g ↦ φ (ρ g x)) (fun h ↦ σ h (φ x))
      fun g ↦ hφ.isIntertwining g x

end Norm

end Representation

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Invariants.NormMapsAndExactness
section










/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/Invariants.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

variable (ρ : Representation k G V) [Fintype G] [Invertible (Fintype.card G : k)]

theorem averageMap_eq_invOf_card_smul_norm :
    ρ.averageMap = ⅟(Fintype.card G : k) • ρ.norm := by
  simp only [averageMap, GroupAlgebra.average, map_smul, map_sum, MonoidAlgebra.of_apply,
    asAlgebraHom_single_one, norm]

@[simp]
theorem range_norm_eq_invariants : LinearMap.range ρ.norm = ρ.invariants := by
  rw [← ρ.isProj_averageMap.range, averageMap_eq_invOf_card_smul_norm]
  refine le_antisymm ?_ (LinearMap.range_smul_le_range _ _)
  convert LinearMap.range_smul_le_range (⅟(Fintype.card G : k) • ρ.norm) (Fintype.card G : k)
  rw [smul_smul, mul_invOf_self, one_smul]

end Representation

namespace Representation

@[simp]
theorem range_norm_trivial (k H : Type*) [CommSemiring k] [Group H] [Fintype H] :
    LinearMap.range (Representation.trivial k H k).norm = Ideal.span {(Nat.card H : k)} := by
  ext x
  simp [Representation.norm, Ideal.mem_span_singleton', mul_comm]

end Representation

namespace Representation

open scoped MonoidAlgebra

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

section Finite

variable [Fintype G]

private theorem norm_leftRegular_single_coeff_one {x : MonoidAlgebra k G}
    (hx : x ∈ (leftRegular k G).invariants) :
    (leftRegular k G).norm (MonoidAlgebra.single 1 (x.coeff 1)) = x := by
  ext g
  have hcoeff : x.coeff g = x.coeff 1 := by
    have h := congrArg (fun z : MonoidAlgebra k G => z.coeff g) (hx g)
    simpa using h.symm
  simp [norm, hcoeff]

private theorem range_norm_free_eq_invariants (ι : Type*) :
    LinearMap.range (ofModule' (k := k) (G := G) (ι →₀ MonoidAlgebra k G)).norm =
      (ofModule' (k := k) (G := G) (ι →₀ MonoidAlgebra k G)).invariants := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact fun g => self_norm_apply _ g x
  · rintro x hx
    have hxi (i : ι) : x i ∈ (leftRegular k G).invariants := fun g => by
      have h := DFunLike.congr_fun (hx g) i
      rwa [DedekindZetaZeroFree.TauCeti.Representation.ofModule'_apply, Finsupp.smul_apply, smul_eq_mul,
        ← asAlgebraHom_ofMulAction_smul_eq_mul, asAlgebraHom_single_one] at h
    refine ⟨Finsupp.mapRange (fun a => MonoidAlgebra.single 1 (a.coeff 1)) (by simp) x, ?_⟩
    ext i : 1
    rw [← norm_leftRegular_single_coeff_one (hxi i)]
    simp only [norm, LinearMap.sum_apply, Finsupp.finsetSum_apply,
      DedekindZetaZeroFree.TauCeti.Representation.ofModule'_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
      smul_eq_mul, ← asAlgebraHom_ofMulAction_smul_eq_mul, asAlgebraHom_single_one]

@[simp]
theorem range_norm_eq_invariants_of_projective (ρ : Representation k G V)
    [Module.Projective k[G] ρ.asModule] :
    LinearMap.range ρ.norm = ρ.invariants := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact fun g => self_norm_apply _ g x
  · rintro x hx
    obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective k[G] ρ.asModule›
    let τ := ofModule' (k := k) (G := G) (ρ.asModule →₀ MonoidAlgebra k G)
    let E : τ.asModule ≃ₗ[k[G]] (ρ.asModule →₀ MonoidAlgebra k G) :=
      DedekindZetaZeroFree.TauCeti.Representation.ofModule'AsModuleEquiv _
    let F : IntertwiningMap τ ρ := (IntertwiningMap.equivLinearMapAsModule τ ρ).symm
      (Finsupp.linearCombination k[G] id ∘ₗ E.toLinearMap)
    let S : IntertwiningMap ρ τ :=
      (IntertwiningMap.equivLinearMapAsModule ρ τ).symm (E.symm.toLinearMap ∘ₗ s)
    have hSx : S x ∈ τ.invariants := fun g => by
      rw [← IntertwiningMap.isIntertwining ρ τ S g x, hx g]
    obtain ⟨y, hy⟩ : S x ∈ LinearMap.range τ.norm := by
      rw [range_norm_free_eq_invariants]
      exact hSx

    have hF : τ.IsIntertwiningMap (ρ.comp ((MulEquiv.refl G : G ≃* G) : G →* G))
        F.toLinearMap := ⟨IntertwiningMap.isIntertwining τ ρ F⟩
    have hN : F (τ.norm y) = ρ.norm (F y) := LinearMap.congr_fun hF.comp_norm y
    have hF_apply (z : ρ.asModule →₀ MonoidAlgebra k G) :
        F z = ρ.asModuleEquiv
          (Finsupp.linearCombination k[G] id (E (τ.asModuleEquiv.symm z))) := by
      simp only [F, IntertwiningMap.equivLinearMapAsModule_symm_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
    have hS_apply (z : V) :
        S z = τ.asModuleEquiv (E.symm (s (ρ.asModuleEquiv.symm z))) := by
      simp only [S, IntertwiningMap.equivLinearMapAsModule_symm_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe]

    have hFS : F (S x) = x := by
      simpa only [hF_apply, hS_apply, LinearEquiv.symm_apply_apply, E.apply_symm_apply,
        LinearEquiv.apply_symm_apply] using congrArg ρ.asModuleEquiv (hs (ρ.asModuleEquiv.symm x))
    exact ⟨F y, by rw [← hN, hy, hFS]⟩

end Finite

end Representation

namespace Representation.IsIrreducible

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

theorem invariants_eq_bot {ρ : Representation k G V} (h : ρ.IsIrreducible)
    (hρ : ρ ≠ trivial k G V) : ρ.invariants = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => by_contra fun hv0 => hρ ?_
  let f : IntertwiningMap (trivial k G k) ρ :=
    (LinearMap.toSpanSingleton k V v).intertwiningMap_of_isIntertwiningMap _ _ fun g c => by
      rw [trivial_apply, LinearMap.toSpanSingleton_apply, map_smul]
      exact congrArg (c • ·) (hv g).symm
  have hf_one : f.toLinearMap 1 = v := by
    simp [f]
  have hsurj : Function.Surjective f.toLinearMap :=
    (IsIrreducible.surjective_or_eq_zero f).resolve_right fun hf =>
      hv0 <| calc
        v = f.toLinearMap 1 := hf_one.symm
        _ = (0 : IntertwiningMap (trivial k G k) ρ).toLinearMap 1 :=
          congrArg (fun φ : IntertwiningMap (trivial k G k) ρ => φ.toLinearMap 1) hf
        _ = 0 := rfl
  ext g x
  obtain ⟨c, rfl⟩ := hsurj x
  simpa using (IntertwiningMap.isIntertwining (trivial k G k) ρ f g c).symm

theorem invariants_eq_bot_of_finrank_ne_one {ρ : Representation k G V} (h : ρ.IsIrreducible)
    (hV : Module.finrank k V ≠ 1) : ρ.invariants = ⊥ := by
  refine h.invariants_eq_bot fun hρ => hV ?_
  subst ρ
  let _ := h.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f : IntertwiningMap (trivial k G k) (trivial k G V) :=
    (LinearMap.toSpanSingleton k V v).intertwiningMap_of_isIntertwiningMap _ _ fun g c => by
      simp only [trivial_apply, LinearMap.toSpanSingleton_apply, map_smul]
  have hsurj : Function.Surjective f.toLinearMap :=
    (IsIrreducible.surjective_or_eq_zero f).resolve_right fun hf =>
      hv <| calc
        v = f.toLinearMap 1 := by simp [f]
        _ = (0 : IntertwiningMap (trivial k G k) (trivial k G V)).toLinearMap 1 :=
          congrArg (fun φ : IntertwiningMap (trivial k G k) (trivial k G V) =>
            φ.toLinearMap 1) hf
        _ = 0 := rfl
  apply finrank_eq_one v hv
  intro w
  obtain ⟨c, hc⟩ := hsurj w
  exact ⟨c, by simpa only [f, LinearMap.intertwiningMap_of_isIntertwiningMap,
    LinearMap.toSpanSingleton_apply] using hc⟩

end Representation.IsIrreducible

namespace DedekindZetaZeroFree.TauCeti

variable {k G : Type*} [CommRing k] [Group G] (S : Subgroup G) [S.Normal]

instance : (Rep.quotientToInvariantsFunctor k S).Additive where

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.CompositionLengthOfIrreducibleExtensions
section







namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps

theorem length_two_of_short_exact
    {k G V W U : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U]
    (ρ : Representation k G V) (σ : Representation k G W)
    (τ : Representation k G U) [σ.IsIrreducible] [τ.IsIrreducible]
    (i : σ.IntertwiningMap ρ) (p : ρ.IntertwiningMap τ)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (he : Function.Exact i p) :
    Module.length (MonoidAlgebra k G) ρ.asModule = 2 := by
  haveI : IsSimpleModule (MonoidAlgebra k G) σ.asModule := inferInstance
  haveI : IsSimpleModule (MonoidAlgebra k G) τ.asModule := inferInstance

  let i' : σ.asModule →ₗ[MonoidAlgebra k G] ρ.asModule :=
    Representation.IntertwiningMap.equivLinearMapAsModule σ ρ i
  let p' : ρ.asModule →ₗ[MonoidAlgebra k G] τ.asModule :=
    Representation.IntertwiningMap.equivLinearMapAsModule ρ τ p
  have hi' : Function.Injective i' := hi
  have hp' : Function.Surjective p' := hp
  have he' : Function.Exact i' p' := he
  have h := Module.length_eq_add_of_exact i' p' hi' hp' he'
  rw [Module.length_eq_one (MonoidAlgebra k G) σ.asModule,
    Module.length_eq_one (MonoidAlgebra k G) τ.asModule] at h
  rw [h]
  norm_num

end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.WordDerivativesAndSmoothOrbits
section








open scoped Manifold ContDiff

namespace DedekindZetaZeroFree

structure HilbertOneParameterGroups
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : Type*) [Fintype B] where
  operator : B → ℝ → H ≃ₗᵢ[ℂ] H
  operator_zero : ∀ b : B, operator b 0 = 1
  operator_add : ∀ (b : B) (s t : ℝ), operator b (s + t) = operator b s * operator b t
  strongly_continuous : ∀ (b : B) (v : H), Continuous (fun t : ℝ => operator b t v)

section LieData

variable (G : Type*) [Group G] [TopologicalSpace G]
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [ChartedSpace V G] [LieGroup (𝓘(ℝ, V)) ∞ G]
variable (B : Type*) [Fintype B]

structure HilbertLieExponentialData where
  basis : Module.Basis B ℝ V
  exponential : V → G
  exponential_zero : exponential 0 = 1
  exponential_add_ray : ∀ (X : V) (s t : ℝ),
    exponential ((s + t) • X) = exponential (s • X) * exponential (t • X)
  exponential_smooth : ContMDiff (𝓘(ℝ, V)) (𝓘(ℝ, V)) ∞ exponential
  exponentialChart : PartialDiffeomorph (𝓘(ℝ, V)) (𝓘(ℝ, V)) V G ∞
  zero_mem_source : (0 : V) ∈ exponentialChart.toPartialEquiv.source
  chart_eq_exponential : ∀ X ∈ exponentialChart.toPartialEquiv.source,
    exponentialChart X = exponential X
  adjoint : G → V ≃ₗ[ℝ] V
  adjoint_smooth : ∀ a b : B,
    ContMDiff (𝓘(ℝ, V)) (𝓘(ℝ, ℝ)) ∞
      (fun g : G => basis.equivFun (adjoint g (basis b)) a)
  exponential_conjugation : ∀ (g : G) (X : V),
    g * exponential X * g⁻¹ = exponential (adjoint g X)

end LieData

section Representation

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [ChartedSpace V G] [LieGroup (𝓘(ℝ, V)) ∞ G]
variable {B : Type*} [Fintype B]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure StronglyContinuousHilbertRepresentation where
  operator : G →* H ≃ₗᵢ[ℂ] H
  strongly_continuous : ∀ v : H, Continuous (fun g : G => operator g v)

variable (D : HilbertLieExponentialData G V B)
variable (π : StronglyContinuousHilbertRepresentation (G := G) (H := H))

noncomputable def hilbertLieOneParameterGroups : HilbertOneParameterGroups H B where
  operator b t := π.operator (D.exponential (t • D.basis b))
  operator_zero b := by simp [D.exponential_zero]
  operator_add b s t := by rw [D.exponential_add_ray, map_mul]
  strongly_continuous b v := by
    exact (π.strongly_continuous v).comp
      (D.exponential_smooth.continuous.comp (continuous_id.smul continuous_const))

end Representation

end DedekindZetaZeroFree

end
