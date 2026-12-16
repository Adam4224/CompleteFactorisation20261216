module

public import BitZBinarySlot
public import BitZClockUniform

@[expose] public section

/-! One activation wires the two parameter buffers to the program.
The deadline is a high bit followed by low zeros in the binary
counter. The buffers live in a separate controller bank. -/
namespace BitZControl
open BitXCode (T)
open BitXHeap BitZBinary BitZClock
open PrintedDovetailRound (allowance Factor)
open BitZPrice (index)
open BitYCutoff (f)
set_option maxHeartbeats 2400000

def power (i : ℕ) : Word := List.replicate i false ++ [true]

theorem power_value (i : ℕ) : value (power i) = 2^i := by
  have low : value (List.replicate i false) = 0 := by
    induction i <;> simp [List.replicate_succ,value, *]
  rw [power,value_append,low]
  simp [value]

def withClock (p : T) (N m k : ℕ) (w : Word) (a : Result) :=
  let n := a.words.2.length + m + 1
  loop (BitYBatch.program p) N (value a.words.1)
    (pad n a.words.2) (pad n (power (m-k))) w a.mem

def activate (c p : T) (d N m k : ℕ) (w : Word) (ram : RAM) :=
  withClock p N m k w (build c d N k ram)

variable {c : T} {d : ℕ}

theorem wired (ok : Works c d) (p : T) (N m k : ℕ) (w : Word) (ram : RAM) (pos : 0 < N) :
    activate c p d N m k w ram =
    BitZSlot.execute (BitYBatch.program p) N (index k N) (f k N) (allowance m k) w
      (build c d N k ram).mem := by
  let a := build c d N k ram
  let u := a.words.2.length + m + 1
  have len : (power (m-k)).length ≤ u := by simp [power,u]; omega
  have wide : a.words.2.length ≤ u := by unfold u; omega
  have eq : (pad u (power (m-k))).length = (pad u a.words.2).length := by
    rw [pad_eq _ _ len,pad_eq _ _ wide]; simp
  have one : value a.words.1 = index k N := by
    rw [show a.words = _ from (ok N k pos ram).words]
    exact value_encode (Nat.lt_size_self _)
  have two : value a.words.2 = f k N := by
    rw [show a.words = _ from (ok N k pos ram).words]
    exact value_encode (Nat.lt_size_self _)
  have readPad (x : Word) (le : x.length ≤ u) : value (pad u x) = value x := by
    rw [pad_eq _ _ le,value_encode ((value_bound _).trans_le (Nat.pow_le_pow_right (by decide) le))]
  unfold activate withClock
  dsimp only
  erw [equivalent _ _ _ _ _ _ _ eq,readPad _ len,readPad _ wide,one,two,power_value]
  rfl

theorem exact_slot (ok : Works c d) (p : T) (N m k : ℕ) (w : Word) (ram : RAM)
    (pos : 0 < N) (enough : allowance m k ≤ w.length) :
    let z := activate c p d N m k w ram
    ∃ x, (FixedProgramDovetail.slot (BitZUnit.epoch p N) m k).read w = some (x,z.tail) ∧
      z.result = x.map Subtype.val := by
  rw [wired ok p N m k w ram pos]
  exact BitZSlot.restart _ _ _ _ _ _ _ enough

theorem active_cost (ok : Works c d) (p : T) (N m k : ℕ) (w : Word) (ram : RAM)
    (pos : 0 < N) :
    let z := activate c p d N m k w ram
    z.charge ≤ (allowance m k+1)*attemptFee N k ∧ z.draws ≤ allowance m k ∧
    z.attempts ≤ allowance m k + 1 ∧ z.tail = w.drop z.draws := by
  rw [wired ok p N m k w ram pos]
  have h := BitZSlot.metered (BitYBatch.program p) N (index k N) (f k N) (allowance m k) w
    (build c d N k ram).mem
  exact ⟨h.charge,h.draws,h.attempts,h.tail⟩

end BitZControl

set_option linter.hashCommand false in
#print axioms BitZControl.exact_slot
set_option linter.hashCommand false in
#print axioms BitZControl.active_cost
