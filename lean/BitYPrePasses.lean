module

public import BitYArithmeticPrime
public import BitYCost
public import SmallFactorLiteralStages

@[expose] public section

/-! The stage predicate needs the answer of the literal test. The
optimized tree avoids computing the discarded metered price. -/
namespace BitYPre

open BitXCode BitXHeap.Tree BitYCost
open BitYArithmetic (primeCode primePrice)

def passesBody : T := .branch (.app (.app leCode (.literal (num 3))) .arg)
  (.literal (.bit false)) (.app primeCode .arg)

def passesCode : T := .lam passesBody

theorem passes_value (l : ℕ) : SmallFactorLiteralStages.passes l =
    (decide (3≤l) && NativeLiteralPrimeTest.test l) := by
  rw [SmallFactorLiteralStages.passes,NativePrimeInstructionClock.test_value]
  rfl

theorem passes_body (l : ℕ) (ρ : T) :
    Within passesBody (.pair (num l) ρ) (.bit (SmallFactorLiteralStages.passes l)) (primePrice l.size+128) := by
  have arg : Counted .arg (.pair (num l) ρ) (num l) 2 := .fst .env
  obtain ⟨i,hi,cmp⟩ := BitYArithmetic.le_counted (Counted.literal (v := num 3)) arg
  have size : min (3:ℕ).size l.size ≤ 2 := (min_le_left _ _).trans (by decide)
  rw [passes_value]
  by_cases good : 3≤l
  · rw [decide_eq_true good] at cmp ⊢
    obtain ⟨j,hj,prime⟩ := BitYArithmetic.prime_counted arg
    exact ⟨_,by omega,.yes cmp prime⟩
  · rw [decide_eq_false good] at cmp ⊢
    exact ⟨_,by omega,.no cmp .literal⟩

theorem passes_counted {p ρ : T} {l c : ℕ} (arg : Within p ρ (num l) c) :
    Within (.app passesCode p) ρ (.bit (SmallFactorLiteralStages.passes l)) (c+primePrice l.size+130) :=
  (Within.app Within.lam arg (passes_body l (.pair passesBody ρ))).mono (by omega)

theorem passes_rule (ρ : T) :
    Realizes (Arrow RN (fun _ => RB)) SmallFactorLiteralStages.passes passesCode ρ := by
  apply Realizes.lam
  rintro l _ rfl
  exact ⟨_,(passes_body l (.pair passesBody ρ)).value,rfl⟩

end BitYPre

set_option linter.hashCommand false in
#print axioms BitYPre.passes_rule
set_option linter.hashCommand false in
#print axioms BitYPre.passes_counted
