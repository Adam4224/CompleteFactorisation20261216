module

public import BitGenusFrobeniusOrbit

@[expose] public section

/-! Rigidity of marked quintic charts over an algebraically closed field.
Regular functions on the affine equation have the form A(x) + y B(x).
Commutation with the involution and regularity of the inverse on the base
force the Frobenius to have an affine x-coordinate and a scalar y-coordinate.
No coordinate matrix or coefficient descent is assumed. -/
noncomputable section
namespace BitGenusSemilinearChart
open Polynomial CantorPointCountBase CantorRawQuinticOrbit BitGenusFrobeniusPoints
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500

variable {K : Type*} [Field K] {f : K[X]}

def flip (P : AffinePoint f) : AffinePoint f :=
  ⟨(P.1.1,-P.1.2), by simpa using P.2⟩

def Regular (i : K →+* K) (h : AffinePoint f → K) : Prop :=
  ∃ A B : K[X], ∀ P : AffinePoint f,
    h P = A.eval (i P.1.1) + i P.1.2 * B.eval (i P.1.1)

variable {p : ℕ} [Fact p.Prime] [CharP K p]

structure Compatible (p : ℕ) [Fact p.Prime] [CharP K p] (F : Equiv.Perm (AffinePoint f)) : Prop where
  flip_commutes : ∀ P, F (flip P) = flip (F P)
  x_regular : Regular (frobenius K p) (fun P => (F P).1.1)
  y_regular : Regular (frobenius K p) (fun P => (F P).1.2)
  inverse_x : Regular (RingHom.id K) (fun P => ((F.symm P).1.1)^p)

private theorem even_part (two : (2 : K) ≠ 0) {i : K →+* K} {h : AffinePoint f → K}
    (reg : Regular i h) (even : ∀ P, h (flip P) = h P) :
    ∃ A : K[X], ∀ P : AffinePoint f, h P = A.eval (i P.1.1) := by
  obtain ⟨A,B,rep⟩ := reg
  refine ⟨A,fun P => ?_⟩
  have eq := rep (flip P)
  rw [even] at eq
  simp only [flip, map_neg] at eq
  apply mul_left_cancel₀ two
  linear_combination rep P + eq

private theorem odd_part (two : (2 : K) ≠ 0) {i : K →+* K} {h : AffinePoint f → K}
    (reg : Regular i h) (odd : ∀ P, h (flip P) = -h P) :
    ∃ B : K[X], ∀ P : AffinePoint f, h P = i P.1.2 * B.eval (i P.1.1) := by
  obtain ⟨A,B,rep⟩ := reg
  refine ⟨B,fun P => ?_⟩
  have eq := rep (flip P)
  rw [odd] at eq
  simp only [flip, map_neg] at eq
  apply mul_left_cancel₀ two
  linear_combination rep P - eq

variable [IsAlgClosed K]

theorem covers (p : ℕ) [Fact p.Prime] (f : K[X]) (z : K) :
    ∃ P : AffinePoint f, P.val.1 ^ p = z := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq z (Fact.out : p.Prime).pos
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (f.eval x) (by decide : 0 < 2)
  exact ⟨⟨(x,y),hy⟩,hx⟩

theorem rigid (two : (2 : K) ≠ 0) (deg : f.natDegree = 5)
    {F : Equiv.Perm (AffinePoint f)} (com : Compatible p F) :
    ∃ d : Move K, f.map (frobenius K p) = transform d f ∧
      ∀ P : AffinePoint f, (F P).val = step p d P.val := by
  obtain ⟨A,ha⟩ := even_part two com.x_regular (fun P => by rw [com.flip_commutes]; rfl)
  obtain ⟨B,hb⟩ := odd_part two com.y_regular (fun P => by rw [com.flip_commutes]; rfl)
  obtain ⟨H,hh⟩ := even_part two com.inverse_x (by
    intro P
    have comm : F.symm (flip P) = flip (F.symm P) := by
      apply F.injective
      rw [F.apply_symm_apply, com.flip_commutes, F.apply_symm_apply]
    rw [comm]
    rfl)
  have inverse : H.comp A = X := by
    apply Polynomial.funext
    intro z
    obtain ⟨P,rfl⟩ := covers p f z
    rw [eval_comp, eval_X]
    change H.eval (A.eval (frobenius K p P.1.1)) = _
    rw [← ha P]
    simpa only [Equiv.symm_apply_apply, RingHom.id_apply] using (hh (F P)).symm
  have ad : A.natDegree = 1 := by
    have de := congrArg Polynomial.natDegree inverse
    rw [natDegree_comp, natDegree_X] at de
    exact Nat.eq_one_of_dvd_one ⟨H.natDegree, by rw [mul_comm]; exact de.symm⟩
  have relation : f.comp A = B^2 * f.map (frobenius K p) := by
    apply Polynomial.funext
    intro z
    obtain ⟨P, hz⟩ := covers p f z
    change frobenius K p P.1.1 = z at hz
    rw [← hz, eval_comp, eval_mul, eval_pow, eval_map, eval₂_at_apply,
      ← ha P, ← (F P).2, hb P, mul_pow, ← map_pow, P.2, mul_comm]
  have fd : (f.map (frobenius K p)).natDegree = 5 :=
    (natDegree_map_eq_of_injective (frobenius K p).injective f).trans deg
  have bd : (B^2 * f.map (frobenius K p)).natDegree = 5 := by
    rw [← relation, natDegree_comp, deg, ad]
  have bn : B ≠ 0 := by
    intro e
    simp [e] at bd
  have fn : f.map (frobenius K p) ≠ 0 := by
    intro e
    simp [e] at fd
  rw [natDegree_mul (pow_ne_zero _ bn) fn, natDegree_pow, fd] at bd
  have bc := eq_C_of_natDegree_eq_zero (show B.natDegree = 0 by omega)
  have nz : B.coeff 0 ≠ 0 := by
    intro e
    exact bn (bc.trans (by rw [e, map_zero]))
  obtain ⟨v,hv,w,aw⟩ := natDegree_eq_one.mp ad
  let c := Units.mk0 (B.coeff 0) nz
  let d : Move K := (c⁻¹,Units.mk0 v hv,w)
  have l : linear d = A := aw
  refine ⟨d,?_,?_⟩
  · rw [transform, l, relation, bc]
    change _ = C (((c⁻¹ : Kˣ) : K)^2) * (C (c : K)^2 * _)
    rw [← mul_assoc, ← map_pow, ← map_mul, ← mul_pow, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_pow, map_one, one_mul]
  · intro P
    apply Prod.ext
    · change (F P).1.1 = v * (P.1.1)^p + w
      rw [ha, ← aw, eval_add, eval_mul, eval_C, eval_X, eval_C]
      rfl
    · change (F P).1.2 = ((c⁻¹ : Kˣ) : K)⁻¹ * P.1.2^p
      rw [hb, bc, eval_C, Units.val_inv_eq_inv_val, inv_inv, mul_comm]
      rfl
end BitGenusSemilinearChart

set_option linter.hashCommand false in
#print axioms BitGenusSemilinearChart.rigid
