module

public import BitXHeapWord

@[expose] public section

/-!
Exit verifier for every finite program. A candidate is emitted one digit
at a time, with a width counter and a sticky overflow flag. The immutable
input and a copy of the candidate stay outside the disposable arena.
-/
namespace BitXHeap
set_option autoImplicit false

/-- For a partial remainder `r`, introduce the next high-to-low input bit.
The division invariant guarantees that subtracting `d` at most once suffices. -/
def reduce (d : Word) (b : Bool) (r : Word) : Word :=
  let s := b :: r
  let z := sub s d false
  (if z.2 then s else z.1).take d.length

theorem reduce_eq (d : Word) (b : Bool) (r : Word)
    (h : r.length = d.length) (small : value r < value d) :
    (reduce d b r).length = d.length ∧
    value (reduce d b r) = (2 * value r + b.toNat) % value d := by
  let x := b :: r
  have hw : x.length = d.length + 1 := by simp [x,h]
  have len : d.length ≤ x.length := by omega
  have cap := value_bound d
  have vx : value x = 2 * value r + b.toNat := rfl
  have twice : value x < 2 * value d := by cases b <;> simp at vx <;> omega
  change (List.take d.length (if (sub x d false).2 then x else (sub x d false).1)).length =
      d.length ∧ value (List.take d.length (if (sub x d false).2 then x else (sub x d false).1)) =
      (2 * value r + b.toNat) % value d
  rw [← vx]
  by_cases lt : value x < value d
  · rw [ite_eq_left ((sub_borrow x d len).mpr lt), List.length_take, min_eq_left len,
      value_take (lt.trans cap), Nat.mod_eq_of_lt lt]
    exact ⟨rfl,rfl⟩
  · have eq := sub_value x d len (Nat.le_of_not_lt lt)
    rw [ite_eq_right (mt (sub_borrow x d len).mp lt), List.length_take, sub_length, min_eq_left len,
      value_take (show value (sub x d false).1 < 2 ^ d.length by omega), eq,
      Nat.mod_eq_sub_mod (Nat.le_of_not_lt lt), Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl,rfl⟩

/-- Recursion on the low-endian input implements a reverse scan. -/
def rem (d : Word) : Word → Word
  | [] => encode d.length 0
  | b :: x => reduce d b (rem d x)

theorem rem_eq (d x : Word) (pos : 0 < value d) :
    (rem d x).length = d.length ∧ value (rem d x) = value x % value d := by
  induction x with
  | nil => rw [rem, encode_length, value_encode (by positivity : 0 < 2^d.length), value,
      Nat.zero_mod]; exact ⟨rfl,rfl⟩
  | cons b x ih =>
    have small : value (rem d x) < value d := by rw [ih.2]; exact Nat.mod_lt _ pos
    rw [rem]
    obtain ⟨len,e⟩ := reduce_eq d b _ ih.1 small
    refine ⟨len, ?_⟩
    rw [e, ih.2, value]
    have decomp : 2 * value x + b.toNat =
        (2 * (value x % value d) + b.toNat) + value d * (2 * (value x / value d)) := by
      calc
        _ = 2 * (value x % value d + value d * (value x / value d)) + b.toNat := by
          rw [Nat.mod_add_div]
        _ = _ := by ring
    rw [decomp, Nat.add_mul_mod_self_left]

def isZero (x : Word) : Bool := !x.any id

theorem isZero_eq (x : Word) : isZero x = true ↔ value x = 0 := by
  induction x with
  | nil => simp [isZero,value]
  | cons b x ih =>
    cases b
    · change (!((false :: x).any id)) = true ↔ 2 * value x + false.toNat = 0
      simpa [isZero] using ih
    · simp [isZero,value]

def verify (x d : Word) : Bool :=
  !isZero d.tail && (sub d x false).2 && isZero (rem d x)

theorem verify_iff (x d : Word) (len : x.length = d.length) :
    verify x d = true ↔ 1 < value d ∧ value d < value x ∧ value d ∣ value x := by
  have big : (!isZero d.tail) = true ↔ 1 < value d := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, isZero_eq]
    cases d with
    | nil => simp [value]
    | cons b d => cases b <;> simp [value]; omega
  rw [verify, Bool.and_eq_true, Bool.and_eq_true, big, sub_borrow d x len.le, isZero_eq,
    and_assoc]
  by_cases h : 1 < value d
  · rw [(rem_eq d x (by omega)).2, Nat.dvd_iff_mod_eq_zero]
  · simp [h]

structure Output where
  digits : Word
  left : ℕ
  overflow : Bool

def Output.blank (b : ℕ) : Output := ⟨encode b 0,b,false⟩

/-- Push a single high-to-low digit. No further allocation on overflow. -/
def Output.push (o : Output) (b : Bool) : Output :=
  match o.left with
  | 0 => {o with overflow := true}
  | n+1 => ⟨(b :: o.digits).take o.digits.length,n,o.overflow⟩

def Output.Fits (o : Output) (b : ℕ) : Prop :=
  o.digits.length = b ∧ o.left ≤ b

theorem Output.blank_fits (b : ℕ) : (blank b).Fits b := by simp [Fits,blank]

theorem Output.push_fits {o : Output} {b : ℕ} (h : o.Fits b) (v : Bool) :
    (o.push v).Fits b := by
  rcases h with ⟨hlen,hle⟩
  cases e : o.left <;> simp [push,e,Fits,hlen]; omega

def Output.finish (o : Output) (x : Word) : Option ℕ :=
  if !o.overflow && verify x o.digits then some (value o.digits) else none

theorem Output.finish_iff {o : Output} {x : Word} {n : ℕ} (h : o.Fits x.length) :
    o.finish x = some n ↔ o.overflow = false ∧ value o.digits = n ∧
      1 < n ∧ n < value x ∧ n ∣ value x := by
  simp only [finish, Bool.and_eq_true, Bool.not_eq_true',
    verify_iff x o.digits h.1.symm]
  split
  · rename_i hx
    simp only [Option.some.injEq]
    constructor
    · intro e; subst n; exact ⟨hx.1,rfl,hx.2⟩
    · exact fun r => r.2.1
  · rename_i hx
    constructor
    · intro e; contradiction
    · rintro ⟨h0,he,hr⟩
      subst n
      exact (hx ⟨h0,hr⟩).elim

end BitXHeap

set_option linter.hashCommand false in
#print axioms BitXHeap.verify_iff
