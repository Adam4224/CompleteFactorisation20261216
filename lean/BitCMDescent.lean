module

public import BitEllipticPrescribedCount
public import BitGenusAffineLang
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

/-! Descent of a scaled cubic and its squared Hasse invariant to the prime field. -/
noncomputable section
namespace BitCMDescent
open GuardedEllipticArithmetic EllipticTraceHasseInvariant Polynomial
open FastEllipticShortOrbits
set_option maxHeartbeats 1200000

private theorem weight {k : Type} [Field k] (a b v : k) (vn : v ≠ 0) (n : ℕ) :
    ((X^3 + C (v^2*a)*X + C (v^3*b))^n : Polynomial k).coeff (2*n) =
      v^n * ((X^3 + C a*X + C b)^n : Polynomial k).coeff (2*n) := by
  have poly : ((X^3 + C (v^2*a)*X + C (v^3*b)) : Polynomial k).comp (C v*X) =
      C (v^3)*(X^3 + C a*X + C b) := by
    simp only [add_comp, pow_comp, X_comp, mul_comp, C_comp, map_mul, map_pow]
    ring
  have eq := congrArg (fun F : Polynomial k => (F^n).coeff (2*n)) poly

  rw [← pow_comp, comp_C_mul_X_coeff, mul_pow, ← map_pow, coeff_C_mul, ← pow_mul,
    show 3*n = n+2*n by omega, pow_add] at eq
  apply mul_right_cancel₀ (pow_ne_zero (2*n) vn)
  rw [eq]
  ring

theorem descend {p : ℕ} [Fact p.Prime] (p9 : 9 < p)
    {k : Type} [Field k] [IsAlgClosed k] [CharP k p] (a b c : k) (t : ℕ) (cn : c ≠ 0)
    (ac : a = c^2*a^p) (bc : b = c^3*b^p) (smooth : 4*a^3+27*b^2 ≠ 0)
    (hs : (t:k)^2 = c * (((X^3+C a*X+C b)^((p-1)/2) : Polynomial k).coeff (p-1))^2) :
    ∃ x y : ZMod p, (model x y).Δ ≠ 0 ∧ invariant x y ^ 2 = (t : ZMod p)^2 := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < p-1 by omega)
  have vn : v ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega : p-1 ≠ 0)] at hv
    exact cn hv.symm
  have vp : v^p = v*c := by
    rw [← hv, ← pow_succ', Nat.sub_add_cancel (by omega)]
  let i : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
  have fixed (d : ℕ) (r : k) (hr : r = c^d*r^p) : ∃ x, i x = v^d*r := by
    apply (BitGenusAffineLang.fixed_iff i (Nat.card_zmod p) _).mp
    rw [mul_pow, pow_right_comm, vp, mul_pow, mul_assoc, ← hr]
  obtain ⟨x,hx⟩ := fixed 2 a ac
  obtain ⟨y,hy⟩ := fixed 3 b bc
  refine ⟨x,y,?_,?_⟩
  · apply (shortNonsingularIff (shortCharacteristics p (by omega)).1 x y).mpr
    intro bad
    have clash := congrArg i bad
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_ofNat, map_ofNat, map_zero, hx, hy] at clash
    apply mul_ne_zero (pow_ne_zero 6 vn) smooth
    linear_combination clash
  · have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨m,hm⟩ := odd
    have half : 2*((p-1)/2) = p-1 := by omega
    have eq := weight a b v vn ((p-1)/2)
    rw [half] at eq
    apply i.injective
    unfold invariant
    rw [map_pow, map_pow, map_natCast, ← coeff_map, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      map_X, map_C, map_C, hx, hy, eq, mul_pow, ← pow_mul,
      Nat.mul_comm ((p-1)/2) 2, half, hv, hs]

end BitCMDescent

set_option linter.hashCommand false in
#print axioms BitCMDescent.descend
