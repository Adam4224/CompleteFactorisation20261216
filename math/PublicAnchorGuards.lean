module

public import PublicDependencyOutput
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

/-! Astra 6.2. The actual homogeneous anchor and the modular unit guards
that precede public square reconstruction. -/

noncomputable section
namespace PublicAnchorGuards
open Polynomial
open scoped Classical

def point (N : ℕ) (r Q : ℤ) : ZMod N := (r : ZMod N) * (Q : ZMod N)⁻¹

theorem denominator_point {N : ℕ} (r Q : ℤ) (hQ : IsUnit (Q : ZMod N)) :
    (Q : ZMod N) * point N r Q = (r : ZMod N) := by
  unfold point
  rw [show (Q : ZMod N) * ((r : ZMod N) * (Q : ZMod N)⁻¹) =
    (r : ZMod N) * ((Q : ZMod N) * (Q : ZMod N)⁻¹) by ring,
    ZMod.mul_inv_of_unit _ hQ, mul_one]

theorem cast_eval (N : ℕ) (f : ℤ[X]) (r : ℤ) :
    ((f.eval r : ℤ) : ZMod N) = aeval (r : ZMod N) f := by
  change (Int.castRingHom (ZMod N)) (f.eval₂ (RingHom.id ℤ) r) =
    f.eval₂ (Int.castRingHom (ZMod N)) (r : ZMod N)
  rw [Polynomial.hom_eval₂, RingHom.comp_id]
  rfl

theorem anchor_root {N : ℕ} (f : ℤ[X]) (r Q : ℤ)
    (h : (f.scaleRoots Q).eval r = (N : ℤ)) (hQ : IsUnit (Q : ZMod N)) :
    aeval (point N r Q) f = 0 := by
  have he := Polynomial.scaleRoots_eval₂_mul (p := f) (Int.castRingHom (ZMod N))
    (point N r Q) Q
  change aeval ((Q : ZMod N) * point N r Q) (f.scaleRoots Q) =
    (Q : ZMod N) ^ f.natDegree * aeval (point N r Q) f at he
  rw [denominator_point r Q hQ, ← cast_eval, h, Int.cast_natCast, ZMod.natCast_self] at he
  exact (hQ.pow _).mul_left_cancel (he.symm.trans (mul_zero _).symm)

theorem scaled_anchor_root {N : ℕ} {f g : ℤ[X]} (r Q A : ℤ)
    (scaled : f.scaleRoots A = C A * g) (h : (f.scaleRoots Q).eval r = (N : ℤ))
    (hQ : IsUnit (Q : ZMod N)) (hA : IsUnit (A : ZMod N)) :
    aeval ((A : ZMod N) * point N r Q) g = 0 := by
  have hr := anchor_root f r Q h hQ
  have hroot := Polynomial.scaleRoots_eval₂_eq_zero (p := f) (s := A)
    (Int.castRingHom (ZMod N)) hr
  change aeval ((A : ZMod N) * point N r Q) (f.scaleRoots A) = 0 at hroot
  rw [scaled, map_mul, aeval_C] at hroot
  exact hA.mul_left_cancel (hroot.trans (mul_zero _).symm)

theorem residue_ne_zero_of_small {N : ℕ} (z : ℤ)
    (hz : z ≠ 0) (hs : z.natAbs < N) : (z : ZMod N) ≠ 0 := by
  intro h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd z N).mp h
  have hd' : N ∣ z.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact (not_le_of_gt hs) (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd')

theorem map_aeval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : R) (f : ℤ[X]) : φ (aeval m f) = aeval (φ m) f := by
  change φ (f.eval₂ (Int.castRingHom R) m) =
    f.eval₂ (Int.castRingHom S) (φ m)
  rw [Polynomial.hom_eval₂,
    Subsingleton.elim (φ.comp (Int.castRingHom R)) (Int.castRingHom S)]

theorem coprime_of_smooth_rough (n N Y : ℕ)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ Y)
    (rough : ∀ p : ℕ, p.Prime → p ∣ N → Y < p) : n.Coprime N := by
  by_contra h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n.gcd N ≠ 1 from h)
  exact (not_lt_of_ge (smooth p hp (hd.trans (Nat.gcd_dvd_left _ _))))
    (rough p hp (hd.trans (Nat.gcd_dvd_right _ _)))

theorem atom_zero_forces_norm_zero {N : ℕ} (f : ℤ[X]) (m : ZMod N) (a b : ℤ)
    (hm : aeval m f = 0) (h : (a : ZMod N) - (b : ZMod N) * m = 0) :
    (((f.scaleRoots b).eval a : ℤ) : ZMod N) = 0 := by
  rw [cast_eval, sub_eq_zero.mp h]
  exact Polynomial.scaleRoots_eval₂_eq_zero (p := f) (s := b)
    (Int.castRingHom (ZMod N)) hm

/-- A clean atom is a modular unit once its actual homogeneous norm is
coprime to the input. This argument does not assume the linear atom is
already a unit, or that its denominator is invertible modulo a divisor. -/
theorem atom_unit_of_norm_coprime {N : ℕ} [NeZero N] (f : ℤ[X]) (m : ZMod N) (a b : ℤ)
    (hm : aeval m f = 0) (clean : ((f.scaleRoots b).eval a).natAbs.Coprime N) :
    IsUnit ((a : ZMod N) - (b : ZMod N) * m) := by
  let z := (a : ZMod N) - (b : ZMod N) * m
  by_contra h
  have hnc : ¬z.val.Coprime N := by
    intro hc
    apply h
    change IsUnit z
    rw [← ZMod.natCast_zmod_val z]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hc
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show z.val.gcd N ≠ 1 from hnc)
  have hpN : p ∣ N := hd.trans (Nat.gcd_dvd_right _ _)
  let φ : ZMod N →+* ZMod p := ZMod.castHom hpN (ZMod p)
  have hφ : φ z = 0 := by
    rw [← ZMod.natCast_zmod_val z, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans (Nat.gcd_dvd_left _ _))
  have haz : (a : ZMod p) - (b : ZMod p) * φ m = 0 := by
    dsimp only [z] at hφ
    rw [map_sub, map_mul, map_intCast, map_intCast] at hφ
    exact hφ
  have hroot : aeval (φ m) f = 0 := by
    rw [← map_aeval, hm, map_zero]
  have hnorm := atom_zero_forces_norm_zero f (φ m) a b hroot haz
  have hD : p ∣ ((f.scaleRoots b).eval a).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hnorm)
  exact (hp.coprime_iff_not_dvd.mp (clean.coprime_dvd_left hD)) hpN

theorem scaled_derivative_aeval {N : ℕ} (f : ℤ[X]) (A : ℤ) (m : ZMod N) :
    (A : ZMod N) * aeval ((A : ZMod N) * m) (derivative (f.scaleRoots A)) =
      (A : ZMod N) ^ f.natDegree * aeval m (derivative f) := by
  have he : (f.scaleRoots A).comp (C A * X) = C (A ^ f.natDegree) * f := by
    have h := Polynomial.scaleRoots_eval₂_mul (p := f) (C : ℤ →+* ℤ[X]) X A
    simpa only [Polynomial.comp, Polynomial.eval₂_C_X, ← map_pow] using h
  have h := congrArg (fun f : ℤ[X] => aeval m (derivative f)) he
  simp only [derivative_comp, derivative_mul, derivative_pow, derivative_C, derivative_X, zero_mul, add_zero,
    mul_zero,
    mul_one, zero_add, map_mul, aeval_comp, aeval_C, aeval_X, map_pow] at h
  have castA : algebraMap ℤ (ZMod N) A = (A : ZMod N) := by rfl
  simpa only [castA,mul_comm] using h

theorem scaled_derivative_unit {N : ℕ} {f g : ℤ[X]} (A : ℤ) (m : ZMod N)
    (scaled : f.scaleRoots A = C A * g) (hA : IsUnit (A : ZMod N))
    (hF : IsUnit (aeval m (derivative f))) :
    IsUnit (aeval ((A : ZMod N) * m) (derivative g)) := by
  have h := scaled_derivative_aeval f A m
  rw [scaled, derivative_mul, derivative_C, zero_mul, zero_add, map_mul, aeval_C] at h
  change (A : ZMod N) * ((A : ZMod N) * aeval ((A : ZMod N) * m) (derivative g)) = _ at h
  have hunit := h.symm ▸ (hA.pow f.natDegree).mul hF
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hunit)

theorem scaled_derivative_zero {N : ℕ} {f g : ℤ[X]} (A : ℤ) (m : ZMod N)
    (scaled : f.scaleRoots A = C A * g) (hA : IsUnit (A : ZMod N)) :
    aeval ((A : ZMod N) * m) (derivative g) = 0 ↔ aeval m (derivative f) = 0 := by
  have h := scaled_derivative_aeval f A m
  rw [scaled, derivative_mul, derivative_C, zero_mul, zero_add, map_mul, aeval_C] at h
  change (A : ZMod N) * ((A : ZMod N) * aeval ((A : ZMod N) * m) (derivative g)) = _ at h
  constructor
  · intro hzero
    rw [hzero, mul_zero, mul_zero] at h
    exact (hA.pow _).mul_left_cancel (h.symm.trans (mul_zero _).symm)
  · intro hzero
    rw [hzero, mul_zero] at h
    exact hA.mul_left_cancel ((hA.mul_left_cancel (h.trans (mul_zero _).symm)).trans
      (mul_zero _).symm)

def line (r Q : ℤ) : ℤ[X] := C Q * X - C r

theorem line_at_anchor {N : ℕ} (r Q : ℤ) (hQ : IsUnit (Q : ZMod N)) :
    aeval (point N r Q) (line r Q) = 0 := by
  simp only [line, map_sub, map_mul, aeval_C, aeval_X]
  change (Q : ZMod N) * point N r Q - (r : ZMod N) = 0
  rw [denominator_point r Q hQ, sub_self]

def derivativeSample (N : ℕ) (base tail : ℤ[X]) (r Q s : ℤ) : ZMod N :=
  aeval (point N r Q) (derivative (base + 2 * line r Q * (tail + C s)))

theorem derivative_affine {N : ℕ} (base tail : ℤ[X]) (r Q s : ℤ)
    (hQ : IsUnit (Q : ZMod N)) :
    derivativeSample N base tail r Q s =
      derivativeSample N base tail r Q 0 + (2 : ZMod N) * (Q : ZMod N) * (s : ZMod N) := by
  have hline : aeval (point N r Q) (line r Q) = 0 := line_at_anchor r Q hQ
  have hder : derivative (line r Q) = C Q := by simp [line, derivative_mul]
  have htwo : derivative (2 : ℤ[X]) = 0 := by
    rw [show (2 : ℤ[X]) = C (2 : ℤ) by norm_num, derivative_C]
  simp only [derivativeSample, derivative_add, derivative_mul, htwo, hder, derivative_C,
    map_add, map_mul, map_zero, aeval_C, Int.cast_zero, zero_mul, mul_zero, mul_one,
    add_zero, zero_add, map_ofNat]
  change _ = _
  -- Evaluate the two occurrences of the vanishing linear factor.
  simp only [hline]
  try simp only [show (algebraMap ℤ (ZMod N)) Q = (Q : ZMod N) by rfl,
    show (algebraMap ℤ (ZMod N)) s = (s : ZMod N) by rfl]
  ring

private theorem eq_of_small_dvd {N : ℕ} {x y : ℤ} (h : ((x - y).natAbs) < N)
    (hd : (N : ℤ) ∣ x - y) : x = y := by
  by_contra hn
  exact (residue_ne_zero_of_small (x - y) (sub_ne_zero.mpr hn) h)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd)

theorem derivative_unique_on_support {N : ℕ} (base tail : ℤ[X]) (r Q : ℤ)
    (T : Finset ℤ) (width : ∀ x ∈ T, ∀ y ∈ T, (x - y).natAbs < N)
    (hQ : IsUnit (Q : ZMod N)) (h2 : IsUnit (2 : ZMod N)) :
    (T.filter fun s => derivativeSample N base tail r Q s = 0).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxT, hzero⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyT, hyzero⟩ := Finset.mem_filter.mp hy
  have he := hzero.trans hyzero.symm
  rw [derivative_affine base tail r Q x hQ, derivative_affine base tail r Q y hQ] at he
  have hc := (h2.mul hQ).mul_left_cancel (add_left_cancel he)
  apply eq_of_small_dvd (width x hxT y hyT)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, hc, sub_self])

theorem derivative_zero_mass {N : ℕ} (base tail : ℤ[X]) (r Q : ℤ)
    (T : Finset ℤ) (width : ∀ x ∈ T, ∀ y ∈ T, (x - y).natAbs < N)
    (hQ : IsUnit (Q : ZMod N)) (h2 : IsUnit (2 : ZMod N))
    (mass : ℤ → ℝ) (cap : ℝ) (hc : 0 ≤ cap) (bound : ∀ x ∈ T, mass x ≤ cap) :
    (∑ s ∈ T with derivativeSample N base tail r Q s = 0, mass s) ≤ cap := by
  have hsize := derivative_unique_on_support base tail r Q T width hQ h2
  have hsum := Finset.sum_le_sum (s := T.filter fun s => derivativeSample N base tail r Q s = 0)
    (fun s hs => bound s (Finset.mem_filter.mp hs).1)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hsizeR : ((T.filter fun s => derivativeSample N base tail r Q s = 0).card : ℝ) ≤ 1 := by
    exact_mod_cast hsize
  exact hsum.trans ((mul_le_mul_of_nonneg_right hsizeR hc).trans_eq (one_mul _))

def zeroExample : ℤ[X] := X ^ 3 - C 27 * X ^ 2 - C 12 * X + C 21

/-- An anchored cubic can have a globally zero derivative at the
public image, before the mandatory derivative guard. -/
theorem derivative_zero_example :
    (2 : ℤ) ^ 3 - 27 * 2 ^ 2 * 3 - 12 * 2 * 3 ^ 2 + 21 * 3 ^ 3 = 35 ∧
      point 35 2 3 = (24 : ZMod 35) ∧
      aeval (point 35 2 3) (derivative zeroExample) = 0 := by
  have hp : point 35 2 3 = (24 : ZMod 35) := by
    let u : (ZMod 35)ˣ := ⟨3,12,by decide,by decide⟩
    have hu : IsUnit ((3 : ℤ) : ZMod 35) := ⟨u,rfl⟩
    apply hu.mul_left_cancel
    rw [denominator_point 2 3 hu]
    decide
  refine ⟨by decide, hp, ?_⟩
  rw [hp]
  simp only [zeroExample, derivative_add, derivative_sub, derivative_mul, derivative_C,
    derivative_X_pow, derivative_X, aeval_C, aeval_X, map_add, map_mul, map_pow,
    map_sub, map_zero, map_one, zero_mul, zero_add, mul_zero, add_zero]
  decide

end PublicAnchorGuards

#print axioms PublicAnchorGuards.scaled_anchor_root
#print axioms PublicAnchorGuards.residue_ne_zero_of_small
#print axioms PublicAnchorGuards.derivative_unique_on_support
#print axioms PublicAnchorGuards.derivative_zero_mass
#print axioms PublicAnchorGuards.atom_unit_of_norm_coprime
#print axioms PublicAnchorGuards.scaled_derivative_unit
#print axioms PublicAnchorGuards.scaled_derivative_zero
#print axioms PublicAnchorGuards.derivative_zero_example
