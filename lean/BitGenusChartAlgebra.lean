module

public import CantorRawQuinticMass
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-! Astra 6.2. Affine-square moves induce base-field isomorphisms of the
coordinate rings of the native hyperelliptic charts. -/

noncomputable section
namespace BitGenusChartAlgebra
open CantorRawQuinticOrbit CantorRawQuinticMass
open scoped Polynomial

variable {K : Type*} [Field K]

abbrev Ambient (K : Type*) [Field K] := MvPolynomial Bool K

def chartRelation (f : K[X]) : Ambient K :=
  MvPolynomial.X true ^ 2 - Polynomial.aeval (MvPolynomial.X false) f

def chartIdeal (f : K[X]) : Ideal (Ambient K) := Ideal.span {chartRelation f}

abbrev CoordinateRing (f : K[X]) := Ambient K ⧸ chartIdeal f

def substitute (m : Move K) : Ambient K →ₐ[K] Ambient K :=
  MvPolynomial.aeval fun i => if i then
    algebraMap K (Ambient K) (↑(m.1⁻¹) : K) * MvPolynomial.X true
  else Polynomial.aeval (MvPolynomial.X false) (linear m)

private theorem sub_x (m : Move K) :
    substitute m (MvPolynomial.X false) = Polynomial.aeval (MvPolynomial.X false) (linear m) := by
  simp [substitute]

private theorem sub_y (m : Move K) :
    substitute m (MvPolynomial.X true) =
      algebraMap K (Ambient K) (↑(m.1⁻¹) : K) * MvPolynomial.X true := by
  simp [substitute]

theorem relation_image (m : Move K) (f : K[X]) :
    substitute m (chartRelation f) =
      (algebraMap K (Ambient K) (↑(m.1⁻¹) : K)) ^ 2 * chartRelation (transform m f) := by
  have unit_mul : algebraMap K (Ambient K) (↑(m.1⁻¹) : K) *
      algebraMap K (Ambient K) (m.1 : K) = 1 := by
    rw [← map_mul]
    simp [← Units.val_mul]
  have unit_sq : (algebraMap K (Ambient K) (↑(m.1⁻¹) : K)) ^ 2 *
      (algebraMap K (Ambient K) (m.1 : K)) ^ 2 = 1 := by
    rw [← mul_pow, unit_mul, one_pow]
  unfold chartRelation transform
  rw [map_sub, map_pow, sub_y, ← Polynomial.aeval_algHom_apply (substitute m), sub_x]
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_comp, mul_pow, mul_sub,
    ← mul_assoc, unit_sq, one_mul]

def descend (m : Move K) (f g : K[X]) (h : transform m f = g) :
    CoordinateRing f →ₐ[K] CoordinateRing g :=
  Ideal.Quotient.liftₐ (chartIdeal f)
    ((Ideal.Quotient.mkₐ K (chartIdeal g)).comp (substitute m)) (by
      intro q hq
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hq
      rw [AlgHom.comp_apply, map_mul, relation_image, h, map_mul]
      have zero : Ideal.Quotient.mkₐ K (chartIdeal g) (chartRelation g) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      rw [map_mul, zero, mul_zero, mul_zero])

theorem descend_mk (m : Move K) (f g : K[X]) (h : transform m f = g) (q : Ambient K) :
    descend m f g h (Ideal.Quotient.mkₐ K (chartIdeal f) q) =
      Ideal.Quotient.mkₐ K (chartIdeal g) (substitute m q) := rfl

theorem sub_reverse (m : Move K) (q : Ambient K) :
    substitute (reverse m) (substitute m q) = q := by
  have h : (substitute (reverse m)).comp (substitute m) = AlgHom.id K (Ambient K) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i
    · rw [AlgHom.comp_apply, sub_x, ← Polynomial.aeval_algHom_apply (substitute (reverse m)),
        sub_x, ← Polynomial.aeval_comp, linearCompose, composeRight, linearIdentity]
      simp
    · rw [AlgHom.comp_apply, sub_y, map_mul, AlgHom.commutes, sub_y, ← mul_assoc,
        ← map_mul]
      simp [reverse, ← Units.val_mul]
  exact DFunLike.congr_fun h q

theorem reverse_transform (m : Move K) (f : K[X]) :
    transform (reverse m) (transform m f) = f := by
  rw [transformCompose, composeRight, transformIdentity]

theorem reverse_reverse (m : Move K) : reverse (reverse m) = m := by
  rcases m with ⟨u, v, w⟩
  simp [reverse, ← mul_assoc, ← Units.val_mul]

/-- The native affine square move induces an isomorphism over the original field. -/
def moveEquiv (m : Move K) (f : K[X]) : CoordinateRing f ≃ₐ[K] CoordinateRing (transform m f) := by
  have forward_reverse (q : Ambient K) : substitute m (substitute (reverse m) q) = q := by
    simpa only [reverse_reverse] using sub_reverse (reverse m) q
  refine AlgEquiv.ofAlgHom (descend m f (transform m f) rfl)
    (descend (reverse m) (transform m f) f (reverse_transform m f)) ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    exact AlgHom.ext fun q => by
      simp only [AlgHom.comp_apply, descend_mk, forward_reverse, AlgHom.id_apply]
  · apply Ideal.Quotient.algHom_ext
    exact AlgHom.ext fun q => by
      simp only [AlgHom.comp_apply, descend_mk, sub_reverse, AlgHom.id_apply]

theorem orbit_coordinate_equiv {f g : K[X]} [Fintype K] (h : orbit f = orbit g) :
    Nonempty (CoordinateRing f ≃ₐ[K] CoordinateRing g) := by
  classical
  have hg : g ∈ orbit g := memOrbit.mpr ⟨identity, transformIdentity g⟩
  rw [← h] at hg
  obtain ⟨m, rfl⟩ := memOrbit.mp hg
  exact ⟨moveEquiv m f⟩

end BitGenusChartAlgebra
