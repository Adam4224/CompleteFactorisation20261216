module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

@[expose] public section

/-! Astra 6.2. A rational function of positive pole order at infinity
defines an actual copy of the rational function field. -/
noncomputable section
namespace RationalMapEmbedding
open Polynomial
open scoped Polynomial
set_option maxHeartbeats 11000000
set_option maxRecDepth 10000
variable {K : Type*} [Field K]

def evalAt (r : RatFunc K) : K[X]→+*RatFunc K :=
  eval₂RingHom (RatFunc.C : K→+*RatFunc K) r

lemma eval_X (r : RatFunc K) : evalAt r X=r :=
  eval₂_X _ _
lemma eval_C (r : RatFunc K) (a : K) : evalAt r (C a)=RatFunc.C a :=
  eval₂_C _ _

private lemma powerDegree (r : RatFunc K) (r0 : r≠0) (n : ℕ) :
    (r^n).intDegree=(n:ℤ)*r.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,RatFunc.intDegree_mul (pow_ne_zero _ r0) r0,ih]
    push_cast
    ring

private lemma dominant {x y : RatFunc K} (x0 : x≠0) (y0 : y≠0)
    (low : y.intDegree < x.intDegree) :
    x+y≠0 ∧ (x+y).intDegree=x.intDegree := by
  have h : (x.denom*y.num).natDegree<(x.num*y.denom).natDegree := by
    rw [natDegree_mul x.denom_ne_zero (RatFunc.num_ne_zero y0),
      natDegree_mul (RatFunc.num_ne_zero x0) y.denom_ne_zero]
    unfold RatFunc.intDegree at low
    omega
  have hsum : x.num*y.denom+x.denom*y.num≠0 := by
    intro e
    have d := natDegree_add_eq_left_of_natDegree_lt h
    rw [e,natDegree_zero] at d
    omega
  have eq := RatFunc.num_denom_add x y
  have nz : x+y≠0 := by
    intro e
    rw [e,RatFunc.num_zero,RatFunc.denom_zero,zero_mul,mul_one] at eq
    exact hsum eq.symm
  refine ⟨nz,?_⟩
  rw [RatFunc.intDegree_add nz,natDegree_add_eq_left_of_natDegree_lt h,
    natDegree_mul (RatFunc.num_ne_zero x0) y.denom_ne_zero,
    natDegree_mul x.denom_ne_zero y.denom_ne_zero]
  unfold RatFunc.intDegree
  push_cast
  ring

/-- Evaluation at a positive-degree rational function is injective, and the
function degree of a nonzero evaluated polynomial is exactly its degree
times the positive degree of that rational function. -/
theorem evaluate (r : RatFunc K) (large : 0<r.intDegree) (P : K[X]) (P0 : P≠0) :
    evalAt r P≠0 ∧ (evalAt r P).intDegree=(P.natDegree:ℤ)*r.intDegree := by
  have r0 : r≠0 := fun z=>by rw [z,RatFunc.intDegree_zero] at large; exact (lt_irrefl _ large)
  suffices S : ∀ n : ℕ, ∀ P : K[X], P.natDegree=n → P≠0 →
    evalAt r P≠0 ∧ (evalAt r P).intDegree=(P.natDegree:ℤ)*r.intDegree by
    exact S _ P rfl P0
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P degree ng
    let c := RatFunc.C P.leadingCoeff * r^P.natDegree
    have cn0 : RatFunc.C P.leadingCoeff≠(0:RatFunc K) := fun e=>
      (leadingCoeff_ne_zero.mpr ng) ((RatFunc.C : K→+*RatFunc K).injective (e.trans (map_zero _).symm))
    have cn : c≠0 := mul_ne_zero cn0 (pow_ne_zero _ r0)
    have cd : c.intDegree = (P.natDegree:ℤ)*r.intDegree := by
      dsimp only [c]
      rw [RatFunc.intDegree_mul, RatFunc.intDegree_C,zero_add,powerDegree r r0]
      · exact cn0
      · exact pow_ne_zero _ r0
    have decomp : evalAt r P=evalAt r P.eraseLead+c := by
      calc
        _ = evalAt r (P.eraseLead+C P.leadingCoeff*X^P.natDegree) := congrArg _ (P.eraseLead_add_C_mul_X_pow.symm)
        _ = _ := by simp only [map_add,map_mul,map_pow,eval_C,eval_X,c]
    by_cases e : P.eraseLead=0
    · rw [decomp,e,map_zero,zero_add]
      exact ⟨cn,cd⟩
    · obtain small|z:= P.eraseLead_natDegree_lt_or_eraseLead_eq_zero
      · have ss := ih _ (small.trans_eq degree) _ rfl e
        have sd : (evalAt r P.eraseLead).intDegree < c.intDegree := by
          rw [ss.2,cd]
          exact mul_lt_mul_of_pos_right (by exact_mod_cast small) large
        rw [decomp,add_comm]
        exact ⟨(dominant cn ss.1 sd).1,(dominant cn ss.1 sd).2.trans cd⟩
      · exact (e z).elim

lemma inj (r : RatFunc K) (large : 0<r.intDegree) : Function.Injective (evalAt r) := by
  intro U V h
  by_contra hd
  apply (evaluate r large (U-V) (sub_ne_zero.mpr hd)).1
  rw [map_sub,h,sub_self]

lemma safe (r : RatFunc K) (large : 0<r.intDegree) :
    nonZeroDivisors K[X]≤(nonZeroDivisors (RatFunc K)).comap (evalAt r) := by
  intro P h
  change evalAt r P∈nonZeroDivisors _
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (evaluate r large _ (mem_nonZeroDivisors_iff_ne_zero.mp h)).1

/-- The literal substitution homomorphism on rational functions. -/
def substit (r : RatFunc K) (large : 0<r.intDegree) : RatFunc K→+*RatFunc K :=
  RatFunc.liftRingHom (evalAt r) (safe r large)

lemma poly (r : RatFunc K) (large : 0<r.intDegree) (P : K[X]) :
    substit r large (algebraMap K[X] (RatFunc K) P)=evalAt r P := by
  have e := RatFunc.liftRingHom_apply_div (evalAt r) (safe r large) P 1
  simpa only [substit,map_one,div_one] using e

/-- Algebraic field of rational functions in the selected r, inside K(X). -/
def subfield (r : RatFunc K) (large : 0<r.intDegree) : Subfield (RatFunc K) :=
  (substit r large).fieldRange

def transported (r : RatFunc K) (large : 0<r.intDegree) :
    RatFunc K≃+*subfield r large :=
  RingEquiv.ofBijective (substit r large).rangeRestrictField
    ⟨(substit r large).rangeRestrictField.injective,fun z=>by
      obtain ⟨x,e⟩:=RingHom.mem_fieldRange.mp z.2
      exact ⟨x,Subtype.ext e⟩⟩

end RationalMapEmbedding
set_option linter.hashCommand false in
#print axioms RationalMapEmbedding.evaluate
set_option linter.hashCommand false in
#print axioms RationalMapEmbedding.transported
