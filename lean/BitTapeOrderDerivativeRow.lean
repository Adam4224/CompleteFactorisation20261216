module

public import BitTapeOrderDerivativeBase

@[expose] public section

/-! One coefficient of the derivative stream, together with its
contribution to the magnitude sum and its unary and binary indices. -/
namespace BitTape.Order.Derivative
open LiteralPublicOrder (Word)
open BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Stream (L record word)
open BitTape.Order.Add (term)
open BitTape.Order.Lift (Slot Mem put tick lit literal store call cp cp_run mv mv_run erase tick_run fuel)
open BitArchiveProductCost (mass)
open BitYReconstruct (derivativeFrom)
set_option maxHeartbeats 3300000
set_option maxRecDepth 10000

def accumulate :=
  ((((absolute.seq (call Add.block 3 7 8)).seq (Block.clear 7)).seq (Block.clear 3)).seq (mv 8 3))

theorem accumulate_exec (p q : Word) (i n : ℕ) (a : L) (x : ℤ) (H : ℕ)
    (h : (n+x.natAbs).size≤H) :
    accumulate.Exec (loaded p q i n a x) (input p q i (n+x.natAbs) a) (52*(H+1)) := by
  let m1 := loaded p q i n a (x.natAbs:ℤ)
  let m2 := put m1 8 (term ((n:ℤ)+(x.natAbs:ℤ)))
  let m3 := put m2 7 []
  let m4 := put m3 3 []
  have a₁ := abs_exec p q i n a x
  have a₂ := store (Add.exec (n:ℤ) (x.natAbs:ℤ)) 3 7 8 m1
  have a₃ := erase 7 m2 (term (x.natAbs:ℤ))
  have a₄ := erase 3 m3 (term (n:ℤ))
  have a₅ := mv_run 8 3 m4 (term ((n:ℤ)+(x.natAbs:ℤ)))
  have e : put (put m4 8 []) 3 (term ((n:ℤ)+(x.natAbs:ℤ))) = input p q i (n+x.natAbs) a := by
    rw [←Nat.cast_add]
    funext j; fin_cases j <;> rfl
  rw [e] at a₅
  have hn : (n:ℤ).natAbs.size ≤ H := by
    rw [Int.natAbs_natCast];exact (Nat.size_le_size (Nat.le_add_right _ _)).trans h
  have hx : (x.natAbs:ℤ).natAbs.size ≤ H := by
    rw [Int.natAbs_natCast];exact (Nat.size_le_size (Nat.le_add_left _ _)).trans h
  have both : ((n:ℤ)+(x.natAbs:ℤ)).natAbs.size≤H := by rwa [←Nat.cast_add,Int.natAbs_natCast]
  have fee := add_le (n:ℤ) (x.natAbs:ℤ) H hn hx
  apply ((((a₁.seq a₂).seq a₃).seq a₄).seq a₅).mono
  simp only [Add.term_length]
  omega

def advance := (((call Add.block 2 4 8).seq (Block.clear 2)).seq (mv 8 2)).seq (tick 5 (.push .mark))

theorem advance_exec (p q : Word) (i n : ℕ) (a : L) (J : ℕ) (h : (i+1).size≤J) :
    advance.Exec (input p q i n a) (input p q (i+1) n a) (42*(J+1)) := by
  let m := input p q i n a
  let m1 := put m 8 (term ((i:ℤ)+1))
  let m2 := put m1 2 []
  let m3 := put (put m2 8 []) 2 (term ((i:ℤ)+1))
  have a₁ := store (Add.exec (i:ℤ) 1) 2 4 8 m
  have a₂ := erase 2 m1 (term (i:ℤ))
  have a₃ := mv_run 8 2 m2 (term ((i:ℤ)+1))
  have a₄ := tick_run 5 m3 (.push .mark) (fuel i)
  have e : put m3 5 ((Cmd.push .mark).act (fuel i)) = input p q (i+1) n a := by
    unfold input
    rw [Nat.cast_succ]
    funext j;fin_cases j <;> first | rfl | simp [put,fuel,Cmd.act,List.replicate_succ]
  rw [e] at a₄
  have hi : (i:ℤ).natAbs.size≤J := by
    rw [Int.natAbs_natCast];exact (Nat.size_le_size (Nat.le_succ _)).trans h
  have h1 : (1:ℤ).natAbs.size≤J := (Nat.size_le_size (show 1 ≤ i+1 by omega)).trans h
  have u : ((i:ℤ)+1).natAbs.size≤J := by rwa [←Nat.cast_succ,Int.natAbs_natCast]
  have fee := add_le (i:ℤ) 1 J hi h1
  apply (((a₁.seq a₂).seq a₃).seq a₄).mono
  simp only [Add.term_length]
  omega

def row := (product.seq accumulate).seq advance

theorem row_exec (p q : Word) (i n : ℕ) (a : L) (x : ℤ) (H J : ℕ)
    (h : (n+x.natAbs).size≤H) (j : (i+1).size≤J) :
    row.Exec (input p (x::q) i n a)
      (input p q (i+1) (n+x.natAbs) ((record (x*(i:ℤ))).reverse++a)) (180*unit H J) := by
  have hx := (Nat.size_le_size (Nat.le_add_left _ _)).trans h
  have hi := (Nat.size_le_size (Nat.le_succ _)).trans j
  have w := widths H J
  have beginRow := product_exec p q i n a x H J hx hi
  exact ((beginRow.seq (accumulate_exec _ _ _ _ _ _ _ h)).seq
    (advance_exec _ _ _ _ _ _ j)).mono (by omega)

end BitTape.Order.Derivative
#print axioms BitTape.Order.Derivative.row_exec
