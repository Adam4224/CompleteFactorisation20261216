module

public import BitProbeDenseDivisionPrice
import all BitCantorDenseDivision

@[expose] public section

/-! Word lengths in one reached dense cancellation. Monicity suffices
also over a composite residue ring. -/
namespace BitYPre
open BitCantorDenseCoefficients BitCantorDenseDegree
open BitCantorDenseDivision (divMod)
open private cancelCondition from BitCantorDenseDivision
open BitCantorDenseDivision (divide)
variable {n w : ℕ} {a b : Dense (ZMod n)}

def cancelWord (a b : Dense (ZMod n)) := monomial (degree a - degree b) (lc a)
def cancelNext (a b : Dense (ZMod n)) := trim (sub a (mul b (cancelWord a b)))

theorem dense_trim_bound (a : Dense (ZMod n)) {k : ℕ} (h : (poly a).degree < k) :
    (trim a).length ≤ k := by
  rw [BitCantorDenseWidth.trim_length]
  have spec := leading_spec a
  cases e : leading a with
  | none => exact Nat.zero_le _
  | some ix =>
    obtain ⟨i,x⟩ := ix
    rw [e] at spec
    have nz : (poly a).coeff i ≠ 0 := by rw [spec.2.1]; exact spec.1
    exact Nat.succ_le_of_lt (WithBot.coe_lt_coe.mp
      ((Polynomial.le_degree_of_ne_zero nz).trans_lt h))

theorem dense_cancel_bound (big : 1<n) (mon : (poly b).Monic)
    (can : zero a=false ∧ degree b ≤ degree a) (ha : a.length ≤ w) :
    (cancelWord a b).length ≤ w ∧ (cancelNext a b).length ≤ w := by
  letI : Fact (1<n) := ⟨big⟩
  have ok := (cancelCondition a b mon).mp can
  constructor
  · have lt := BitProbeDenseLengths.degree_lt_length a
    rw [Polynomial.degree_eq_natDegree ok.2] at lt
    have small : (poly a).natDegree < a.length := WithBot.coe_lt_coe.mp lt
    simp only [cancelWord,monomial,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil,degree_eq]
    omega
  have drop : (poly (sub a (mul b (cancelWord a b)))).degree < (poly a).degree := by
    simp only [cancelWord,sub_eq,mul_eq,monomial_eq,degree_eq,lc_eq]
    exact Polynomial.div_wf_lemma ok mon
  exact (dense_trim_bound _ (drop.trans (BitProbeDenseLengths.degree_lt_length a))).trans ha

theorem dense_add_length_le (a b : Dense (ZMod n)) :
    (add a b).length ≤ max a.length b.length := by
  induction a generalizing b with
  | nil => simp [add]
  | cons x xs ih =>
    cases b with
    | nil => simp [add]
    | cons y ys =>
      simp only [add,List.length_cons]
      have := ih ys
      omega

theorem cancel_bounds (big : 1<n) (mon : (poly b).Monic) (ha : a.length ≤ w) (k : ℕ) :
    (divide b k a).1.length ≤ w ∧ (divide b k a).2.length ≤ w := by
  induction k generalizing a with
  | zero => exact ⟨Nat.zero_le _,ha⟩
  | succ k ih =>
    rw [divide]
    split
    · rename_i can
      obtain ⟨hw,hp⟩ := dense_cancel_bound big mon can ha
      obtain ⟨hq,hr⟩ := ih hp
      refine ⟨?_,hr⟩
      exact (dense_add_length_le _ _).trans (max_le hw hq)
    · exact ⟨Nat.zero_le _,ha⟩

theorem dense_division_length (big : 1<n) (ha : a.length ≤ w) (b : Dense (ZMod n)) :
    (divMod a b).1.length ≤ w ∧ (divMod a b).2.length ≤ w := by
  unfold divMod
  split
  · rename_i yes
    exact cancel_bounds big ((lc_eq b).symm.trans yes) ha _
  · exact ⟨Nat.zero_le _,ha⟩

end BitYPre

set_option linter.hashCommand false in
#print axioms BitYPre.dense_division_length
