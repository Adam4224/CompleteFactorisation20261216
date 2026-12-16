module

public import MainParentChildIncidences
public import BinaryFieldTargets

@[expose] public section

/-! Astra 6.2. Dehomogenization of the actual coefficient tape and its stored
homogeneous evaluations. -/
noncomputable section
namespace NativeSampledPolynomial

open Polynomial
open scoped Classical BigOperators
open MainParentChildIncidences (tapeForm)
open FifthIncoming (sampledForm drawCoordinate)

def ofForm {d : ℕ} (F : FieldIncidences.Form d) : ℤ[X] :=
  ∑ i : Fin (d+1), monomial i.val (F i)

theorem coeff_at {d : ℕ} (F : FieldIncidences.Form d) (i : Fin (d+1)) :
    (ofForm F).coeff i.val = F i := by
  classical
  rw [ofForm, finsetSum_coeff]
  calc
    _ = (monomial i.val (F i)).coeff i.val := by
      apply Finset.sum_eq_single
      · intro j _ ne
        rw [coeff_monomial_apply, ite_eq_right (fun e => ne (Fin.ext e))]
      · simp
    _ = _ := coeff_monomial_same _ _

theorem coeff_above {d i : ℕ} (F : FieldIncidences.Form d) (hi : d < i) :
    (ofForm F).coeff i = 0 := by
  classical
  rw [ofForm, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_monomial_apply, ite_eq_right (fun e => by have := j.isLt; omega)]

theorem natDegree_le {d : ℕ} (F : FieldIncidences.Form d) : (ofForm F).natDegree ≤ d := by
  apply natDegree_le_iff_degree_le.mpr
  exact (degree_le_iff_coeff_zero _ _).mpr (fun i hi => coeff_above F (Nat.cast_lt.mp hi))

theorem natDegree_eq {d : ℕ} (F : FieldIncidences.Form d) (nonzero : F (Fin.last d) ≠ 0) :
    (ofForm F).natDegree = d := by
  apply le_antisymm (natDegree_le F)
  apply le_natDegree_of_ne_zero
  exact (coeff_at F (Fin.last d)).trans_ne nonzero

theorem map_ofForm {d : ℕ} (q : ℕ) (F : FieldIncidences.Form d) :
    (ofForm F).map (Int.castRingHom (ZMod q)) = FifthWindowCase.baseForm q F := by
  simp only [ofForm, FifthWindowCase.baseForm, Polynomial.map_sum, map_monomial, C_mul_X_pow_eq_monomial]
  rfl

theorem homogeneousEval {d : ℕ} (F : FieldIncidences.Form d) (a b : ℤ)
    (degree : (ofForm F).natDegree = d) :
    ((ofForm F).scaleRoots b).eval a = ProjectiveRoots.homogeneous F a b := by
  rw [eval_eq_sum_range, natDegree_scaleRoots, degree, ← Fin.sum_univ_eq_sum_range]
  unfold ProjectiveRoots.homogeneous
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_scaleRoots, degree, coeff_at]
  ring

theorem eval_ofForm {d : ℕ} (F : FieldIncidences.Form d) (a : ℤ) :
    (ofForm F).eval a = ∑ i : Fin (d+1), F i * a ^ i.val := by
  simp [ofForm, Polynomial.eval_finsetSum, eval_monomial]

abbrev decoded {n : ℕ} (xs : List (Option ℤ)) :=
  VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)

def free {n : ℕ} (xs : List (Option ℤ)) : ℤ[X] :=
  ofForm (PhysicalFiniteSampler.decode (n+2) xs : Fin ((n+1)+1) → ℤ)

def rational (Q r : ℕ) : ℤ[X] := C (Q : ℤ) * X - C (r : ℤ)

theorem perturb {n : ℕ} (Q r : ℕ) (B : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) :
    ofForm (tapeForm Q r B xs) = ofForm B + 2 * rational Q r * free (n:=n) xs := by
  apply Polynomial.funext
  intro a
  rw [eval_add, eval_mul, eval_mul]
  simp only [rational, eval_sub, eval_mul, eval_C, eval_X]
  have decodedLen : (decoded (n:=n) xs).length = n+2 := by simp [decoded, VectorCoefficientLaw.listed]
  have zero : drawCoordinate (decoded (n:=n) xs) (n+2) = 0 := by
    have last : (decoded (n:=n) xs)[n+2]? = none := List.getElem?_eq_none decodedLen.le
    simp [drawCoordinate, last]
  have coordinate (j : Fin (n+2)) :
      drawCoordinate (decoded (n:=n) xs) j.val = PhysicalFiniteSampler.decode (n+2) xs j := by
    exact congrFun (PhysicalFiniteSampler.inverse (PhysicalFiniteSampler.decode (n+2) xs)) j
  rw [eval_ofForm, eval_ofForm, free, eval_ofForm]
  simp only [show (2 : ℤ[X]).eval a = 2 by simp]
  change (∑ i : Fin (n+2+1), sampledForm Q r B (decoded (n:=n) xs) i * a ^ i.val) = _
  simp_rw [sampledForm, add_mul, Finset.sum_add_distrib, mul_assoc (2:ℤ), ← Finset.mul_sum]
  apply congrArg (fun z : ℤ => (∑ i : Fin (n+2+1), B i * a ^ i.val) + 2*z)
  rw [show (∑ i : Fin (n+2+1), ((Q:ℤ)*(if i.val=0 then 0 else
        drawCoordinate (decoded (n:=n) xs) (i.val-1)) -
        (r:ℤ)*drawCoordinate (decoded (n:=n) xs) i.val) * a ^ i.val) =
      (Q:ℤ)*(∑ i : Fin (n+2+1), (if i.val=0 then 0 else
        drawCoordinate (decoded (n:=n) xs) (i.val-1)) * a ^ i.val) -
      (r:ℤ)*(∑ i : Fin (n+2+1), drawCoordinate (decoded (n:=n) xs) i.val * a ^ i.val) by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring]
  have L : (∑ i : Fin (n+2+1), (if i.val=0 then 0 else
        drawCoordinate (decoded (n:=n) xs) (i.val-1)) * a ^ i.val) =
      a * ∑ i : Fin (n+2), PhysicalFiniteSampler.decode (n+2) xs i * a ^ i.val := by
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, if_true, zero_mul, zero_add, Fin.val_succ, Nat.succ_ne_zero,
      if_false, Nat.add_sub_cancel, pow_succ]
    apply Finset.sum_congr rfl
    intro i _
    rw [coordinate]
    ring
  have R : (∑ i : Fin (n+2+1), drawCoordinate (decoded (n:=n) xs) i.val * a ^ i.val) =
      ∑ i : Fin (n+2), PhysicalFiniteSampler.decode (n+2) xs i * a ^ i.val := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl (fun i _ => by rw [coordinate])
  rw [L,R]
  ring

theorem binary {n : ℕ} (Q r : ℕ) (B : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) :
    BinaryFieldTargets.bin (ofForm (tapeForm Q r B xs)) = FifthWindowCase.baseForm 2 B := by
  rw [perturb]
  simp only [Polynomial.map_add, Polynomial.map_mul]
  have hz : (2 : ℤ[X]).map (Int.castRingHom (ZMod 2)) = 0 := by
    change Polynomial.mapRingHom (Int.castRingHom (ZMod 2)) 2 = 0
    rw [map_ofNat]
    change C (2 : ZMod 2) = 0
    rw [show (2 : ZMod 2) = 0 by decide, C_0]
  rw [hz, zero_mul, zero_mul, add_zero, map_ofForm]

theorem physicalAnchor {n : ℕ} (Q r : ℕ) (B : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) :
    FieldIncidences.evaluation (tapeForm Q r B xs) (r,Q) =
      FieldIncidences.evaluation B (r,Q) :=
  FifthIncoming.sampledAnchor B _ (by simp [VectorCoefficientLaw.listed])

theorem leading {d : ℕ} (F : FieldIncidences.Form d) (nonzero : F (Fin.last d) ≠ 0) :
    (ofForm F).leadingCoeff = F (Fin.last d) := by
  rw [leadingCoeff, natDegree_eq F nonzero]
  exact coeff_at F (Fin.last d)

theorem oddLeading {n : ℕ} (Q r : ℕ) (B : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) {f₂ : (ZMod 2)[X]}
    (prescribed : FifthWindowCase.baseForm 2 B = f₂) (monic : f₂.Monic)
    (deg : f₂.natDegree = n+2) :
    ((tapeForm Q r B xs (Fin.last (n+2))) : ZMod 2) = 1 := by
  have h := congrArg (fun p : (ZMod 2)[X] => p.coeff (n+2))
    ((binary Q r B xs).trans prescribed)
  change ((ofForm (tapeForm Q r B xs)).map (Int.castRingHom (ZMod 2))).coeff (n+2) =
    f₂.coeff (n+2) at h
  rw [coeff_map] at h
  have hc : (ofForm (tapeForm Q r B xs)).coeff (n+2) = tapeForm Q r B xs (Fin.last (n+2)) :=
    coeff_at _ (Fin.last (n+2))
  rw [hc] at h
  have ht : f₂.coeff (n+2) = 1 := by
    rw [← deg]
    exact monic.coeff_natDegree
  exact h.trans ht

end NativeSampledPolynomial
