module

public import BitTapeNatBits
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! The high-first output buffer exposes all leading zeros before any
significant bit. Omitting this prefix gives the canonical low-first word. -/
namespace BitTape.Rect
open BitXHeap (value encode value_append value_bound)

def stripHigh : List Bool → List Bool
  | false :: xs => stripHigh xs
  | xs => xs

def trim (xs : List Bool) : List Bool := (stripHigh xs.reverse).reverse

private theorem value_snoc_zero (xs : List Bool) : value (xs ++ [false]) = value xs := by
  simp [value_append,value]

private theorem value_strip (xs : List Bool) : value (stripHigh xs).reverse = value xs.reverse := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => simpa only [stripHigh,List.reverse_cons,value_snoc_zero] using ih
    | true => rfl

private theorem size_snoc_one (xs : List Bool) : (value (xs ++ [true])).size = xs.length+1 := by
  have upper : (value (xs ++ [true])).size ≤ xs.length+1 := Nat.size_le.mpr (by simpa using value_bound (xs ++ [true]))
  have lower : 2^xs.length ≤ value (xs ++ [true]) := by simp [value_append,value]
  have enough : xs.length < (value (xs ++ [true])).size := by
    by_contra! h
    exact (not_lt_of_ge lower) (Nat.size_le.mp h)
  exact Nat.le_antisymm upper enough

private theorem size_strip (xs : List Bool) : (stripHigh xs).length = (value xs.reverse).size := by
  induction xs with
  | nil => simp [stripHigh,value]
  | cons b xs ih =>
    cases b with
    | false => simpa only [stripHigh,List.reverse_cons,value_snoc_zero] using ih
    | true => simpa only [stripHigh,List.length_cons,List.reverse_cons,List.length_reverse] using
        (size_snoc_one xs.reverse).symm

theorem trim_eq (xs : List Bool) : trim xs = encode (value xs).size (value xs) := by
  have size : (trim xs).length = (value xs).size := by simp only [trim,List.length_reverse,size_strip,List.reverse_reverse]
  have eq : value (trim xs) = value xs := by simp only [trim,value_strip,List.reverse_reverse]
  calc
    trim xs = encode (trim xs).length (value (trim xs)) := (BitXHeap.encode_value _).symm
    _ = _ := by rw [size,eq]

end BitTape.Rect
