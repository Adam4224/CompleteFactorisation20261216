module

public import BitCantorDenseCoefficients

@[expose] public section

/-! Degree, zero detection and removal of trailing zeros without making a
`Polynomial` or proving any algorithmic proposition. -/
namespace BitCantorDenseDegree

open Polynomial BitCantorDenseCoefficients
open scoped Polynomial

variable {R : Type*} [CommRing R] [DecidableEq R]

def leading : Dense R → Option (ℕ × R)
  | [] => none
  | a :: q =>
    match leading q with
    | none => if a = 0 then none else some (0,a)
    | some (i,x) => some (i+1,x)

theorem leading_spec (p : Dense R) :
    match leading p with
    | none => poly p = 0
    | some (i,x) => x ≠ 0 ∧ (poly p).coeff i = x ∧ ∀ j, i < j → (poly p).coeff j = 0 := by
  induction p with
  | nil => rfl
  | cons a q ih =>
    cases found : leading q with
    | none =>
      rw [found] at ih
      simp only [leading, found]
      by_cases ha : a = 0
      · simp [if_pos ha,poly, ih, ha]
      · rw [if_neg ha]
        refine ⟨ha, ?_, ?_⟩
        · simp [poly, ih]
        · intro j hj
          simp [poly, ih, Polynomial.coeff_C, Nat.ne_of_gt hj]
    | some ix =>
      obtain ⟨i,x⟩ := ix
      rw [found] at ih
      simp only [leading, found]
      obtain ⟨hx,hc,high⟩ := ih
      refine ⟨hx, ?_, ?_⟩
      · simp [poly, Polynomial.coeff_X_mul, hc]
      · intro j hj
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have above : i < j := by omega
        simp [poly, Polynomial.coeff_X_mul, high j above]

def degree (p : Dense R) : ℕ := ((leading p).map Prod.fst).getD 0

def lc (p : Dense R) : R := ((leading p).map Prod.snd).getD 0

def zero (p : Dense R) : Bool := (leading p).isNone

theorem degree_eq (p : Dense R) : degree p = (poly p).natDegree := by
  have h := leading_spec p
  cases eq : leading p with
  | none =>
    rw [eq] at h
    simp [degree, eq, h]
  | some ix =>
    obtain ⟨i,x⟩ := ix
    rw [eq] at h
    obtain ⟨hx,hc,high⟩ := h
    have nz : (poly p).coeff i ≠ 0 := by rwa [hc]
    simpa [degree, eq] using
      le_antisymm (Polynomial.le_natDegree_of_ne_zero nz)
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr high)

theorem lc_eq (p : Dense R) : lc p = (poly p).leadingCoeff := by
  have h := leading_spec p
  have deg := degree_eq p
  cases eq : leading p with
  | none =>
    rw [eq] at h
    simp [lc, eq, h]
  | some ix =>
    obtain ⟨i,x⟩ := ix
    rw [eq] at h
    simp only [degree, eq, Option.map_some, Option.getD_some] at deg
    simpa only [lc, eq, Option.map_some, Option.getD_some, ← Polynomial.coeff_natDegree, ← deg]
      using h.2.1.symm

theorem zero_eq (p : Dense R) : zero p = true ↔ poly p = 0 := by
  have h := leading_spec p
  cases eq : leading p with
  | none =>
    rw [eq] at h
    simp [zero, eq, h]
  | some ix =>
    obtain ⟨i,x⟩ := ix
    rw [eq] at h
    have hn : poly p ≠ 0 := fun hz => h.1 (by simpa [hz] using h.2.1.symm)
    simp [zero, eq, hn]

def trim : Dense R → Dense R
  | [] => []
  | a :: as =>
    match trim as with
    | [] => if a = 0 then [] else [a]
    | b :: bs => a :: b :: bs

theorem trim_eq (p : Dense R) : poly (trim p) = poly p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    rw [trim, poly, ← ih]
    cases trim as with
    | nil => by_cases h : a = 0 <;> simp [poly, h]
    | cons b bs => rfl

end BitCantorDenseDegree

set_option linter.hashCommand false in
#print axioms BitCantorDenseDegree.degree_eq
