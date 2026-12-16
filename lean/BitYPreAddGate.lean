module

public import BitYPreDenseOps
public import BitYPreScalarAdapter

@[expose] public section

/-! The alternate addition code is entered only on the fixed dense
genus-two list bounds and a nontrivial modulus. -/
namespace BitYPre

open BitXCode BitYCost
open BitCantorDenseCoefficients (Dense)
open BitCantorDenseStep (Pair)

def nthTail : ℕ → T → T
  | 0,p => p
  | k+1,p => .snd (nthTail k p)

def lengthTest (k : ℕ) (p : T) : T :=
  .branch (nthTail k p) (.literal (.bit true)) (.literal (.bit false))

theorem nth_tail_counted {P ρ : T} {n c : ℕ} {p : Dense (ZMod n)}
    (h : Within P ρ (denseTree p) c) (k : ℕ) :
    Within (nthTail k P) ρ (denseTree (p.drop k)) (c+k) := by
  induction k with
  | zero => simpa only [nthTail,List.drop_zero,Nat.add_zero] using h
  | succ k ih =>
    rw [nthTail,← List.tail_drop]
    have eq : (denseTree (p.drop k)).right = denseTree (p.drop k).tail := by
      cases p.drop k <;> rfl
    rw [← eq,Nat.add_succ]
    exact ih.snd

theorem length_test_counted {P ρ : T} {n c k : ℕ} {p : Dense (ZMod n)}
    (h : Within P ρ (denseTree p) c) :
    Within (lengthTest k P) ρ (.bit (decide (p.length≤k))) (c+k+2) := by
  have tail := nth_tail_counted h k
  cases out : p.drop k with
  | nil =>
    have le := (List.drop_eq_nil_iff.mp out)
    rw [out] at tail
    rw [decide_eq_true le]
    exact .no tail Within.literal
  | cons x q =>
    have le : ¬ p.length≤k := fun le => List.cons_ne_nil _ _ (out.symm.trans (List.drop_eq_nil_iff.mpr le))
    rw [out] at tail
    rw [decide_eq_false le]
    exact .yes tail Within.literal

def andTest (x y : T) : T := .branch x (.literal (.bit false)) y

theorem and_test_counted {x y ρ : T} {a b : Bool} {i j : ℕ}
    (ha : Within x ρ (.bit a) i) (hb : Within y ρ (.bit b) j) :
    Within (andTest x y) ρ (.bit (a&&b)) (i+j+2) := by
  cases a
  · exact (Within.no (b := y) ha Within.literal).mono (by omega)
  · exact (Within.yes (a := .literal (.bit false)) ha hb).mono (by omega)

def smallAdd {n : ℕ} (f : Dense (ZMod n)) (a b : Pair n) : Prop :=
  1<n ∧ f.length≤7 ∧ a.u.length≤3 ∧ a.v.length≤2 ∧ b.u.length≤3 ∧ b.v.length≤2

instance {n : ℕ} (f : Dense (ZMod n)) (a b : Pair n) : Decidable (smallAdd f a b) := by
  unfold smallAdd
  infer_instance

def addGate : T :=
  andTest (.app (.app leCode (.literal (num 2))) (index 3))
    (andTest (lengthTest 7 (index 2))
      (andTest (lengthTest 3 (.fst (index 1)))
        (andTest (lengthTest 2 (.fst (.snd (index 1))))
          (andTest (lengthTest 3 (.fst (index 0))) (lengthTest 2 (.fst (.snd (index 0))))))))

theorem gate_counted {ρ ft aTree bTree : T} {n : ℕ} {f : Dense (ZMod n)} {a b : Pair n}
    (hn : Within (index 3) ρ (num n) 8) (hf : Within (index 2) ρ ft 6)
    (ha : Within (index 1) ρ aTree 4) (hb : Within (index 0) ρ bTree 2)
    (fr : RL (RZ n) f ft) (ar : PairRel n a aTree) (br : PairRel n b bTree) :
    Within addGate ρ (.bit (decide (smallAdd f a b))) 240 := by
  have ht := le_apply (Within.literal (y := num 2)) hn
  have fa : Within (index 2) ρ (denseTree f) 6 := dense_eq fr ▸ hf
  have au : Within (.fst (index 1)) ρ (denseTree a.u) 5 := dense_eq ar.1 ▸ ha.fst
  have av : Within (.fst (.snd (index 1))) ρ (denseTree a.v) 6 := dense_eq ar.2.1 ▸ ha.snd.fst
  have bu : Within (.fst (index 0)) ρ (denseTree b.u) 3 := dense_eq br.1 ▸ hb.fst
  have bv : Within (.fst (.snd (index 0))) ρ (denseTree b.v) 4 := dense_eq br.2.1 ▸ hb.snd.fst
  have all := and_test_counted ht (and_test_counted (length_test_counted (k := 7) fa)
    (and_test_counted (length_test_counted (k := 3) au) (and_test_counted (length_test_counted (k := 2) av)
      (and_test_counted (length_test_counted (k := 3) bu) (length_test_counted (k := 2) bv)))))
  have cost : min (2:ℕ).size n.size ≤ 2 := (min_le_left _ _).trans (by decide)
  have equivalent : (decide (2≤n) && (decide (f.length≤7) && (decide (a.u.length≤3) &&
      (decide (a.v.length≤2) && (decide (b.u.length≤3) && decide (b.v.length≤2)))))) =
      decide (smallAdd f a b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,smallAdd]
    rfl
  rw [equivalent] at all
  exact all.mono (by omega)

end BitYPre
