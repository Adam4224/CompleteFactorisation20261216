module

public import BitProbeDenseLengths
public import Batteries.Tactic.OpenPrivate
import all BitCantorDenseDivision

@[expose] public section

/-! Reached word costs of dense monic long division. Each list pass charges
a fixed number of word operations per cell and a final termination check.
All modular operations, equality tests, list operations and counters are
charged at word scale. The conversion to bit cost is separate. -/
namespace BitProbeDenseDivisionPrice
open BitProbeDenseArithmetic BitProbeDenseLengths BitCantorDenseCoefficients
open BitCantorDenseDegree (trim trim_eq zero degree degree_eq lc lc_eq)
open BitCantorDenseDivision (divMod)
open private cancelCondition from BitCantorDenseDivision
open BitCantorDenseDivision (divide)
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000

variable {p : ℕ} [Fact p.Prime]

def scan (m : ℕ) := 10*(m+1)

/-- The guard inspects the dividend twice (zero and degree) and the divisor once. -/
def guardCost (m n : ℕ) := 8 + 2*scan m + scan n

/-- Each of the n convolution rows scales the w coefficients, shifts the
previous result and adds at most n+w entries. Include length scans as well. -/
def productCost (n w : ℕ) := 4 + n*(8 + 2*scan w + scan (n+w))

/-- The two degrees and the leading coefficient are recomputed when forming
the monomial. The remaining passes cover its construction, the dense
product, negation, subtraction, trimming and quotient addition. -/
def stepCost (m n w q : ℕ) :=
  guardCost m n + 24 + 2*scan m + scan n + 2*scan w + productCost n w +
    3*scan (m+n+w) + scan (w+q)

def steps (b : Word (p:=p)) : ℕ → Word (p:=p) →
    (Word (p:=p) × Word (p:=p)) × ℕ
  | 0,a => (([],a),4)
  | fuel+1,a =>
    if zero a = false ∧ degree b ≤ degree a then
      let z := monomial (degree a - degree b) (lc a)
      let next := trim (sub a (mul b z))
      let result := steps b fuel next
      ((add z result.1.1,result.1.2),
        stepCost a.length b.length z.length result.1.1.length + result.2)
    else (([],a),guardCost a.length b.length)

private theorem steps_value (b : Word (p:=p)) (fuel : ℕ) (a : Word (p:=p)) :
    (steps b fuel a).1 = divide b fuel a := by
  induction fuel generalizing a with
  | zero => rfl
  | succ fuel ih =>
    rw [steps,divide]
    split
    · simp only [ih]
    · rfl

/-- Include the initial monicity test, and the fuel scan only if needed. -/
def meter (a b : Word (p:=p)) : (Word (p:=p) × Word (p:=p)) × ℕ :=
  if lc b = 1 then
    let result := steps b (degree a + 1) a
    (result.1,8 + scan b.length + scan a.length + result.2)
  else (([],a),8 + scan b.length)

def bill (a b : Word (p:=p)) : ℕ := (meter a b).2

theorem value (a b : Word (p:=p)) : (meter a b).1 = divMod a b := by
  unfold meter divMod
  split
  · exact steps_value _ _ _
  · rfl

def cap (n : ℕ) : ℕ := 1000*(n+2)^3

private theorem step_bound (m n w q k : ℕ) (hm : m ≤ k) (hn : n ≤ k)
    (hw : w ≤ k) (hq : q ≤ k) : stepCost m n w q ≤ 800*(k+2)^2 := by
  apply le_trans (b := stepCost k k k k)
  · unfold stepCost productCost guardCost scan
    gcongr
  · unfold stepCost productCost guardCost scan
    nlinarith

private theorem steps_bound (b : Word (p:=p)) (fuel : ℕ) (a : Word (p:=p))
    (n : ℕ) (ha : a.length ≤ n) (hb : b.length ≤ n) (hm : (poly b).Monic) :
    (steps b fuel a).1.1.length ≤ n ∧ (steps b fuel a).2 ≤ (fuel+1)*(800*(n+2)^2) := by
  induction fuel generalizing a with
  | zero =>
    simp only [steps,List.length_nil]
    constructor
    · exact Nat.zero_le _
    · nlinarith
  | succ fuel ih =>
    rw [steps]
    split
    · rename_i can
      have ok := (cancelCondition a b hm).mp can
      let z := monomial (degree a - degree b) (lc a)
      let next := trim (sub a (mul b z))
      have width : z.length ≤ n := by
        have lt := degree_lt_length a
        rw [Polynomial.degree_eq_natDegree ok.2] at lt
        have small : (poly a).natDegree < a.length := WithBot.coe_lt_coe.mp lt
        simp only [z,monomial,List.length_append,List.length_replicate,List.length_cons,
          List.length_nil,degree_eq]
        omega
      have drop : (poly (sub a (mul b z))).degree < (poly a).degree := by
        simp only [z,sub_eq,mul_eq,monomial_eq,degree_eq,lc_eq]
        exact Polynomial.div_wf_lemma ok hm
      have fit : next.length ≤ n := (trim_bound _ (drop.trans (degree_lt_length a))).trans ha
      obtain ⟨q,cost⟩ := ih next fit
      constructor
      · exact (add_length z _).trans (max_le width q)
      · exact (add_le_add (step_bound _ _ _ _ n ha hb width q) cost).trans_eq (by ring)
    · simp only [List.length_nil]
      refine ⟨Nat.zero_le _,?_⟩
      unfold guardCost scan
      have extra := Nat.zero_le ((fuel+1)*(800*(n+2)^2))
      nlinarith

theorem bound (a b : Word (p:=p)) (n : ℕ) (ha : a.length ≤ n) (hb : b.length ≤ n) :
    bill a b ≤ cap n := by
  unfold bill meter cap
  split
  · rename_i hm
    have mon : (poly b).Monic := (lc_eq b).symm.trans hm
    have deg : degree a ≤ n := by
      rw [degree_eq]
      by_cases az : poly a = 0
      · simp [az]
      have lt := degree_lt_length a
      rw [Polynomial.degree_eq_natDegree az] at lt
      exact (WithBot.coe_lt_coe.mp lt).le.trans ha
    have cost := (steps_bound b (degree a + 1) a n ha hb mon).2
    apply le_trans (b := 8 + scan n + scan n + (n+2)*(800*(n+2)^2))
    · exact add_le_add (by unfold scan; omega)
        (cost.trans (Nat.mul_le_mul_right _ (by omega)))
    · unfold scan
      nlinarith [Nat.zero_le (n^3)]
  · unfold scan
    nlinarith [Nat.zero_le (n^3)]

end BitProbeDenseDivisionPrice
#print axioms BitProbeDenseDivisionPrice.value
#print axioms BitProbeDenseDivisionPrice.bound
