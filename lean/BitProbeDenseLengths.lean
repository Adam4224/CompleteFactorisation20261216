module

public import BitProbeDenseArithmetic
public import BitCantorDenseWidth

@[expose] public section

/-! Word lengths for the dense modular arithmetic used by the probe splitter. -/
namespace BitProbeDenseLengths
open BitCantorDenseCoefficients BitProbeDenseArithmetic
open BitCantorDenseDegree (degree_eq leading leading_spec trim trim_eq)
open BitCantorDenseDivision (divMod div_eq mod_eq)
open BitCantorDenseWidth (trim_idem trim_length length_bound)
open scoped Polynomial
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

variable {p : ℕ} [Fact p.Prime]

theorem add_length (a b : Word (p:=p)) : (add a b).length ≤ max a.length b.length := by
  induction a generalizing b with
  | nil => simp [add]
  | cons x xs ih =>
    cases b with
    | nil => simp [add]
    | cons y ys =>
      simp only [add,List.length_cons]
      have := ih ys
      omega

theorem sub_length (a b : Word (p:=p)) : (sub a b).length ≤ max a.length b.length := by
  simpa only [sub,neg,List.length_map] using add_length a (neg b)

theorem mul_length (a b : Word (p:=p)) : (mul a b).length ≤ a.length + b.length := by
  induction a with
  | nil => simp [mul]
  | cons x xs ih =>
    rw [mul]
    apply (add_length _ _).trans
    simp only [scale,List.length_map,List.length_cons]
    omega

omit [Fact p.Prime] in
theorem degree_lt_length (a : Word (p:=p)) : (poly a).degree < a.length := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  simp only [coeff_eq,BitCantorDenseCoefficients.coeff,List.getD_eq_getElem?_getD,
    List.getElem?_eq_none hi, Option.getD_none]

/-- This bound is valid at cutoff zero, including a padded zero word. -/
theorem trim_bound (a : Word (p:=p)) {n : ℕ} (h : (poly a).degree < n) :
    (trim a).length ≤ n := by
  rw [trim_length]
  have spec := leading_spec a
  cases e : leading a with
  | none => exact Nat.zero_le _
  | some ix =>
    obtain ⟨i,x⟩ := ix
    rw [e] at spec
    have nz : (poly a).coeff i ≠ 0 := by rw [spec.2.1]; exact spec.1
    exact Nat.succ_le_of_lt (WithBot.coe_lt_coe.mp
      ((Polynomial.le_degree_of_ne_zero nz).trans_lt h))

theorem trim_length_le (a : Word (p:=p)) : (trim a).length ≤ a.length :=
  trim_bound a (degree_lt_length a)

theorem monic_length (a : Word (p:=p)) : (monic a).length ≤ a.length := by
  unfold monic
  exact (trim_length_le _).trans (by simp [scale])

theorem rem_length (a b : Word (p:=p)) : (rem a b).length ≤ a.length := by
  unfold rem
  apply trim_bound
  rw [mod_eq]
  exact Polynomial.degree_modByMonic_le_left.trans_lt (degree_lt_length a)

theorem rem_length_right (a b : Word (p:=p)) (hn : poly b ≠ 0) :
    (rem a b).length ≤ b.length := by
  have ht : trim (rem a b) = rem a b := trim_idem _
  rw [← ht]
  apply trim_bound
  rw [rem_value]
  exact (Polynomial.degree_mod_lt _ hn).trans (degree_lt_length b)

theorem gcdLoop_length (n : ℕ) (a b : Word (p:=p)) :
    (gcdLoop n a b).length ≤ max a.length b.length := by
  induction n generalizing a b with
  | zero => exact le_max_right _ _
  | succ n ih =>
    rw [gcdLoop]
    split
    · exact le_max_right _ _
    · apply (ih (rem b a) a).trans
      exact max_le ((rem_length b a).trans (le_max_right _ _)) (le_max_left _ _)

theorem gcd_length (a b : Word (p:=p)) :
    (BitProbeDenseArithmetic.gcd a b).length ≤ max a.length b.length :=
  gcdLoop_length a.length a b

theorem residue_length (a g : Word (p:=p)) (hg : (poly g).Monic) :
    (residue a g).length ≤ g.length := by
  unfold residue
  apply trim_bound
  rw [mod_eq]
  exact (Polynomial.degree_modByMonic_lt _ hg).trans (degree_lt_length g)

theorem power_length (g a : Word (p:=p)) (e : ℕ) (hg : (poly g).Monic) :
    (power g a e).length ≤ g.length := by
  rw [power]
  by_cases z : e = 0
  · simp only [dite_eq_left z]
    exact residue_length _ _ hg
  · simp only [dite_eq_right z]
    split <;> exact residue_length _ _ hg

theorem start_length (g : Word (p:=p)) (hg : poly g ≠ 0) :
    (start g).length ≤ g.length := by
  have ht : trim (start g) = start g := trim_idem _
  rw [← ht]
  apply trim_bound
  rw [start,monic_value,gcd_value,Polynomial.degree_normalize]
  exact (Polynomial.degree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) hg).trans_lt
    (degree_lt_length g)

theorem start_length_monic (g : Word (p:=p)) (hg : (poly g).Monic) :
    (start g).length ≤ g.length := start_length g hg.ne_zero

theorem split_length {g a l r : Word (p:=p)} (h : split g a = some (l,r)) :
    l.length ≤ g.length ∧ r.length ≤ g.length := by
  unfold BitProbeDenseArithmetic.split at h
  dsimp only at h
  split at h
  · rename_i valid
    cases h
    constructor
    · have lt := valid.2
      rw [degree_eq,degree_eq] at lt
      have nz : poly g ≠ 0 := by
        intro eq
        rw [eq,Polynomial.natDegree_zero] at lt
        omega
      have fit := degree_lt_length g
      rw [Polynomial.degree_eq_natDegree nz] at fit
      have small := WithBot.coe_lt_coe.mp fit
      apply (length_bound _ (trim_idem _)).trans
      exact (Nat.succ_le_of_lt lt).trans small.le
    · apply trim_bound
      rw [div_eq]
      exact (Polynomial.degree_divByMonic_le _ _).trans_lt (degree_lt_length g)
  · contradiction

end BitProbeDenseLengths
#print axioms BitProbeDenseLengths.split_length
#print axioms BitProbeDenseLengths.power_length
#print axioms BitProbeDenseLengths.start_length
#print axioms BitProbeDenseLengths.gcdLoop_length
