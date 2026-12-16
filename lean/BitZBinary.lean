module

public import BitZRestart

@[expose] public section

/-! Binary registers for the two deadlines. The slot counter is
decremented once per admitted instruction. A failed finish decrements
it once more before restarting, unless it is already zero. -/
namespace BitZBinary
open BitXHeap
set_option maxHeartbeats 2000000

theorem canonical (a : Word) : encode a.length (value a) = a :=
  word_eq (by simp) (value_encode (value_bound a))

def pad (u : ℕ) (a : Word) : Word := a ++ List.replicate (u-a.length) false

theorem pad_eq (u : ℕ) (a : Word) (h : a.length ≤ u) :
    pad u a = encode u (value a) := by
  apply word_eq (by simp [pad]; omega)
  have lo := (value_bound a).trans_le (Nat.pow_le_pow_right (by decide) h)
  have zero : value (List.replicate (u-a.length) false) = 0 := by
    generalize u-a.length = i
    induction i <;> simp [List.replicate_succ,value, *]
  rw [pad,value_append,zero,value_encode lo,Nat.mul_zero,Nat.add_zero]

def smaller (a b : Word) := if (sub a b false).2 then a else b

theorem smaller_eq (a b : Word) (h : a.length = b.length) :
    value (smaller a b) = min (value a) (value b) := by
  unfold smaller
  simp only [sub_borrow a b h.ge]
  split <;> omega

theorem zero (a : Word) : isZero a = true ↔ value a = 0 := by
  have h := zero_encode (value_bound a)
  rwa [canonical] at h

theorem decrease {a : Word} (nz : isZero a ≠ true) :
    dec a = encode a.length (value a - 1) := by
  have pos := mt (zero a).mpr nz
  have h : value a - 1 + 1 = value a := by omega
  have cap : value a - 1 + 1 < 2^a.length := by rw [h]; exact value_bound _
  have e := dec_encode cap
  rw [h,canonical] at e
  exact e

def spend : ℕ → Word → Word
  | 0,a => a
  | n+1,a => if isZero a then a else spend n (dec a)

theorem spend_eq (n : ℕ) (a : Word) :
    (spend n a).length = a.length ∧ value (spend n a) = value a - n := by
  induction n generalizing a with
  | zero => simp [spend]
  | succ n ih =>
    rw [spend]
    split
    · rename_i z
      rw [(zero a).mp z]
      simp
    · rename_i nz
      rw [(ih _).1,(ih _).2,decrease nz,encode_length,value_encode
        ((Nat.sub_le _ _).trans_lt (value_bound a))]
      omega

end BitZBinary
