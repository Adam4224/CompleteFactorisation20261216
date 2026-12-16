module

public import BitTapeRadixPass
public import BitTapeCompile

@[expose] public section

/-! Stable least-significant-bit radix sorting on a fixed three-tape
controller. The key marker terminates the final pass. -/
namespace BitTape.StableRadix

private theorem length_prefix (d r : ℕ) (xs : List Row) :
    (block d r (radix d xs)).length = (input (d+r) xs).length := by
  induction d generalizing r with
  | zero => simp [input, radix]
  | succ d ih =>
    rw [radix, length_bucket_block]
    refine (length_width (show d+1+r=d+(r+1) by omega) (radix d xs)).trans ?_
    rw [ih, show d+(r+1)=d+1+r by omega]

private theorem run_prefix (d r : ℕ) (xs : List Row) (nonempty : xs ≠ []) :
    Runs rule .start (store (input (d+r) xs) [] [])
      .start (store (block d r (radix d xs)) [] []) (d*(3*(input (d+r) xs).length+3)) := by
  induction d generalizing r with
  | zero => simpa [input, radix] using Runs.refl (P:=rule) .start (store (block 0 r xs) [] [])
  | succ d ih =>
    have lengthBefore := length_prefix d (r+1) xs
    have remains : radix d xs ≠ [] := by
      intro empty
      rw [empty, block_nil, List.length_nil] at lengthBefore
      have rows := length_rows 0 (d+(r+1)) xs
      change xs.length ≤ (input (d+(r+1)) xs).length at rows
      have positive := List.length_pos_iff.mpr nonempty
      omega
    have next := pass d r (radix d xs) remains
    rw [lengthBefore] at next
    have all := (ih (r+1)).trans next
    rw [show d+(r+1)=d+1+r by omega] at all
    simpa only [radix, Nat.add_mul, one_mul] using all

private theorem finish (w : ℕ) (xs : List Row) :
    Runs rule .start (store (output w xs) [] []) .done (store (output w xs) [] []) 1 := by
  cases xs with
  | nil => exact Control.stop_empty
  | cons x xs => exact Control.stop_mark

private theorem radix_empty (w : ℕ) : radix (V:=List Bool) w [] = [] := by
  induction w with
  | zero => rfl
  | succ w ih => simp [radix, ih, bucket]

/-- The input width is an invariant of the encoding and absent from the rule. -/
theorem runs_sharp (w : ℕ) (xs : List Row) :
    Runs rule .start (store (input w xs) [] []) .done (store (output w (radix w xs)) [] [])
      (w*(3*(input w xs).length+3)+1) := by
  by_cases empty : xs = []
  · subst xs
    rw [radix_empty]
    exact Control.stop_empty.mono (Nat.le_add_left _ _)
  · have main := run_prefix w 0 xs empty
    rw [Nat.add_zero] at main
    exact main.trans (finish w (radix w xs))

theorem runs (w : ℕ) (xs : List Row) :
    Runs rule .start (store (input w xs) [] []) .done (store (output w (radix w xs)) [] [])
      (10*(w+1)*((input w xs).length+1)) := by
  let L := (input w xs).length
  apply (runs_sharp w xs).mono
  change w*(3*L+3)+1 ≤ 10*(w+1)*(L+1)
  calc
    _ ≤ (w+1)*(3*L+3) := by rw [Nat.add_mul, one_mul]; omega
    _ = (w+1)*(3*(L+1)) := congrArg (fun t => (w+1)*t) (by rw [Nat.mul_add, Nat.mul_one])
    _ = 3*(w+1)*(L+1) := by rw [←Nat.mul_assoc, Nat.mul_comm (w+1) 3]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- The physical machine uses exactly the same controller on every width.
Its final random position agrees with the starting position. -/
theorem halts (w : ℕ) (xs : List Row) (p : ℕ) (stream : Stream) :
    (compile rule .done).Halts stream (enter .start (store (input w xs) [] []) p)
      (enter .done (store (output w (radix w xs)) [] []) p)
      (2*(w*(3*(input w xs).length+3)+1)) :=
  (runs_sharp w xs).halts stopped p stream

end BitTape.StableRadix
#print axioms BitTape.StableRadix.runs
#print axioms BitTape.StableRadix.halts
