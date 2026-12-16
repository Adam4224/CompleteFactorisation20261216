module

public import ProbeTuples
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Astra 6.2. The possible exceptional zero in a quadratic probe
extension and the conversion from a dyadic log mass to the unweighted
one-third detection threshold. -/
noncomputable section
namespace QuadraticProbeMass
open Finset Real
open scoped BigOperators Classical

inductive Correction
  | absent
  | nontrivial
  | trivial

def inertMain : Correction → ℝ → ℝ → ℝ
  | .absent, x, _ => x/4
  | .nontrivial, x, i => x/4+i/2
  | .trivial, x, i => x/4-i/2

/-- The only negative correction is the one also subtracted from
the total over the base field. The two interval errors may have
either sign. -/
theorem signed {X I J M total inert E : ℝ} (f : Correction)
    (mj : M=X/2-J) (jz : 0≤J) (iz : 0≤I)
    (common : f=.trivial → I=J)
    (allErr : |total-M|≤E) (inertErr : |inert-inertMain f X I|≤E) :
    total≤M+E ∧ M/2-E≤ inert := by
  obtain ⟨_,hi⟩ := abs_le.mp allErr
  obtain ⟨lo,_⟩ := abs_le.mp inertErr
  refine ⟨by linarith only [hi],?_⟩
  cases f with
  | absent => simp only [inertMain] at lo;linarith only [lo,mj,jz]
  | nontrivial => simp only [inertMain] at lo;linarith only [lo,mj,jz,iz]
  | trivial =>
    have eq := common rfl
    simp only [inertMain] at lo
    linarith only [lo,mj,eq]

/-- Every object has log weight in the same short interval. The error
in either log mass includes the cost of the higher residue degrees. -/
theorem hits {ι : Type*} (S I : Finset ι) (w : ι→ℝ) {l h M E : ℝ}
    (sub : I⊆S) (lp : 0<l) (weighted : ∀i∈S,l≤w i ∧ w i≤h)
    (span : h≤9*l/8) (small : E≤M/16)
    (upper : ∑i∈S,w i≤M+E) (lower : M/2-E≤∑i∈I,w i) :
    S.card≤3*I.card := by
  have ls : (S.card:ℝ)*l≤∑i∈S,w i := by
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (fun i hi => (weighted i hi).1))
  have hi : ∑i∈I,w i≤(I.card:ℝ)*h := by
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (fun i ii => (weighted i (sub ii)).2))
  have whi := mul_le_mul_of_nonneg_left span (Nat.cast_nonneg I.card)
  have all := ls.trans upper
  have det := lower.trans (hi.trans whi)
  have comp : (S.card:ℝ)*l≤(3*(I.card:ℝ))*l := by
    nlinarith only [all,det,small,mul_nonneg (Nat.cast_nonneg I.card) lp.le,
      mul_nonneg (Nat.cast_nonneg S.card) lp.le]
  have cards := le_of_mul_le_mul_right comp lp
  exact_mod_cast cards

theorem dyadic {X : ℝ} (Xtwo : 0<X/2) (large : 8*log 2≤log (X/2)) :
    log X≤9*log (X/2)/8 := by
  have pos : 0<X := by linarith only [Xtwo]
  rw [log_div pos.ne' (by norm_num)] at *
  linarith only [large]

end QuadraticProbeMass
#print axioms QuadraticProbeMass.signed
#print axioms QuadraticProbeMass.hits
#print axioms QuadraticProbeMass.dyadic
