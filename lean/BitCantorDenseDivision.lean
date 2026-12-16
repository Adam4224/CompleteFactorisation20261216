module

public import BitCantorDenseDegree

@[expose] public section

/-! Native monic division. Only reached cancellation terms are constructed.
The mutable representation can discard canceled highest coefficients at each step. -/
namespace BitCantorDenseDivision

open Polynomial BitCantorDenseCoefficients BitCantorDenseDegree
open scoped Polynomial

set_option maxHeartbeats 1200000

variable {R : Type*} [CommRing R] [Nontrivial R] [DecidableEq R]

def divide (q : Dense R) : ℕ → Dense R → Dense R × Dense R
  | 0, p => ([], p)
  | fuel+1, p =>
    if zero p = false ∧ BitCantorDenseDegree.degree q ≤ BitCantorDenseDegree.degree p then
      let z := BitCantorDenseCoefficients.monomial (BitCantorDenseDegree.degree p - BitCantorDenseDegree.degree q) (lc p)
      let tail := divide q fuel (trim (sub p (mul q z)))
      (add z tail.1, tail.2)
    else ([], p)

def divMod (p q : Dense R) : Dense R × Dense R :=
  if lc q = 1 then divide q (BitCantorDenseDegree.degree p + 1) p else ([], p)

private noncomputable def image (a : Dense R × Dense R) : R[X] × R[X] := (poly a.1, poly a.2)

private theorem cancelCondition (p q : Dense R) (hq : Monic (poly q)) :
    (zero p = false ∧ BitCantorDenseDegree.degree q ≤ BitCantorDenseDegree.degree p) ↔
      ((poly q).degree ≤ (poly p).degree ∧ poly p ≠ 0) := by
  have hz : zero p = false ↔ poly p ≠ 0 := by
    change zero p = false ↔ ¬ poly p = 0
    rw [← zero_eq p]
    cases zero p <;> simp
  rw [hz, degree_eq, degree_eq]
  by_cases hp : poly p = 0
  · simp [hp]
  · simp [hp, Polynomial.degree_eq_natDegree hp, Polynomial.degree_eq_natDegree hq.ne_zero]

private theorem divide_eq (q : Dense R) (hq : Monic (poly q)) (fuel : ℕ) (p : Dense R)
    (bound : poly p ≠ 0 → (poly p).natDegree < fuel) :
    image (divide q fuel p) = Polynomial.divModByMonicAux (poly p) hq := by
  classical
  induction fuel generalizing p with
  | zero =>
    have hz : poly p = 0 := by
      by_contra hn
      exact (Nat.not_lt_zero _) (bound hn)
    rw [divide, Polynomial.divModByMonicAux]
    simp [image, poly, hz]
  | succ fuel ih =>
    by_cases can : (poly q).degree ≤ (poly p).degree ∧ poly p ≠ 0
    · have decideCan := (cancelCondition p q hq).2 can
      let z := BitCantorDenseCoefficients.monomial (BitCantorDenseDegree.degree p - BitCantorDenseDegree.degree q) (lc p)
      have z_eq : poly z = C (poly p).leadingCoeff * X^((poly p).natDegree-(poly q).natDegree) := by
        simp only [z, monomial_eq, degree_eq, lc_eq]
      let tail := trim (sub p (mul q z))
      have tail_eq : poly tail = poly p - poly q * poly z := by
        simp only [tail, trim_eq, sub_eq, mul_eq]
      have drop : (poly tail).degree < (poly p).degree := by
        rw [tail_eq, z_eq]
        exact Polynomial.div_wf_lemma can hq
      have nextBound (hn : poly tail ≠ 0) : (poly tail).natDegree < fuel := by
        rw [Polynomial.degree_eq_natDegree hn, Polynomial.degree_eq_natDegree can.2] at drop
        have hd : (poly tail).natDegree < (poly p).natDegree := by exact_mod_cast drop
        have h := bound can.2
        omega
      have next := ih tail nextBound
      rw [divide, if_pos decideCan, Polynomial.divModByMonicAux, dif_pos can]
      have fst := congrArg Prod.fst next
      have snd := congrArg Prod.snd next
      simp only [image] at fst snd
      change (poly (add z (divide q fuel tail).1), poly (divide q fuel tail).2) = _
      rw [add_eq, fst, snd, tail_eq, z_eq]
    · have decideCannot := mt (cancelCondition p q hq).1 can
      rw [divide, if_neg decideCannot, Polynomial.divModByMonicAux, dif_neg can]
      rfl

theorem divMod_eq (p q : Dense R) :
    poly (divMod p q).1 = poly p /ₘ poly q ∧ poly (divMod p q).2 = poly p %ₘ poly q := by
  classical
  unfold divMod Polynomial.divByMonic Polynomial.modByMonic
  by_cases hm : (poly q).Monic
  · have decideMonic : lc q = 1 := (lc_eq q).trans hm
    rw [if_pos decideMonic, dif_pos hm, dif_pos hm]
    have eq := divide_eq q hm (BitCantorDenseDegree.degree p + 1) p (fun _ => by simp [degree_eq])
    exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
  · have decideNot : lc q ≠ 1 := fun h => hm ((lc_eq q).symm.trans h)
    rw [if_neg decideNot, dif_neg hm, dif_neg hm]
    exact ⟨rfl, rfl⟩

theorem div_eq (p q : Dense R) : poly (divMod p q).1 = poly p /ₘ poly q := (divMod_eq p q).1

theorem mod_eq (p q : Dense R) : poly (divMod p q).2 = poly p %ₘ poly q := (divMod_eq p q).2

end BitCantorDenseDivision

set_option linter.hashCommand false in
#print axioms BitCantorDenseDivision.divMod_eq
