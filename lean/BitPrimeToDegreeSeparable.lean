module

public import Mathlib.FieldTheory.SeparableDegree

@[expose] public section

/-! Astra 6.2. A finite extension whose degree is prime to the
characteristic is separable, as seen directly on each minimal polynomial. -/
namespace BitPrimeToDegreeSeparable
open Polynomial IntermediateField
open scoped Polynomial

theorem actual {p : ℕ} {F E : Type*} [Field F] [Field E] [Algebra F E] [CharP F p]
    [FiniteDimensional F E] (unit : ¬p∣Module.finrank F E) : Algebra.IsSeparable F E := by
  constructor
  intro z
  have integral : IsIntegral F z := IsIntegral.of_finite F z
  let P := minpoly F z
  have irr : Irreducible P := minpoly.irreducible integral
  refine (separable_iff_derivative_ne_zero irr).mpr (fun zero=>unit ?_)
  have dpos : 0<P.natDegree := minpoly.natDegree_pos integral
  have h := congrArg (fun f : F[X]=>f.coeff (P.natDegree-1)) zero
  change P.derivative.coeff (P.natDegree-1)=0 at h
  rw [coeff_derivative, Nat.sub_add_cancel dpos] at h
  have top : P.coeff P.natDegree≠0 := leadingCoeff_ne_zero.mpr irr.ne_zero
  have c0 : (P.natDegree:F)=0 := by
    have c := (mul_eq_zero.mp h).resolve_left top
    rwa [←Nat.cast_one (R:=F),←Nat.cast_add,Nat.sub_add_cancel dpos] at c
  have divis : p∣P.natDegree := (CharP.cast_eq_zero_iff F p _).mp c0
  have fd := Module.finrank_mul_finrank F (IntermediateField.adjoin F ({z}:Set E)) E
  rw [IntermediateField.adjoin.finrank integral] at fd
  exact dvd_trans divis ⟨_,fd.symm⟩

end BitPrimeToDegreeSeparable

set_option linter.hashCommand false in
#print axioms BitPrimeToDegreeSeparable.actual
