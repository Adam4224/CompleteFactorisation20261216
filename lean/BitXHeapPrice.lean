module

public import BitXHeapPhysical

@[expose] public section

/-!
Charged bit operations for the physical interpreter. A log is proof data.
It specifies the order of transfers and which instruction opens a fair bit.
The interpreter does not store a history. Uniform local passes deliberately
include padding. The register file and small supervisor scratch are a
separate addressed bank; the arena uses the actual bit addresses `keys`.

One local digit has 128 single-bit operations reserved. This covers reading
two bits and a borrow, the Boolean full subtractor in BitXHeapWord, and
writing a digit and a borrow. It also covers the simpler increments, tests
and copies. A pass over w+1 digits can build an address of length ≤ 3w+1 by
copying the two parts, advance its index by ripple carry, and move a digit.
The cell itself is charged again at its own address. A node transfer has
exactly one such pass per addressed cell. A dispatch reserves eight passes
for testing/decrementing the counter, selecting the action, equality or
incrementing top, register update, output shift and output decrement.
The terminal verifier performs additional passes for its division.
-/
namespace BitXHeap
set_option autoImplicit false

inductive Traffic where
  | nil
  | gate
  | cell (store : Bool) (addr : ℕ)
  | coin
  | seq (s t : Traffic)
  | repeat (n : ℕ) (s : Traffic)

local infixr:65 " ;; " => Traffic.seq

def scratch (r w : ℕ) : ℕ := (r+64)*(w+1)

def Traffic.price (r w : ℕ) : Traffic → ℕ
  | .nil => 0
  | .gate => 1 + (scratch r w).size
  | .cell _ i => 1 + i.size
  | .coin => 1
  | .seq s t => s.price r w + t.price r w
  | .repeat n s => n * s.price r w

def Traffic.draws : Traffic → ℕ
  | .nil | .gate | .cell .. => 0
  | .coin => 1
  | .seq s t => s.draws + t.draws
  | .repeat n s => n * s.draws

/-- The register slab contains the r pointers and r bit registers plus
fixed scratch words for the two nodes, address, offset, counters,
input, result, remainder, difference and iteration state. -/
def sweep (w : ℕ) : Traffic := .repeat (w+1) (.repeat 128 .gate)

def transfer (w : ℕ) (store : Bool) : List ℕ → Traffic
  | [] => .nil
  | i :: is => sweep w ;; .cell store i ;; transfer w store is

def fetch (w : ℕ) (a : Word) : Traffic := transfer w false (keys w a)
def put (w : ℕ) (a : Word) : Traffic := transfer w true (keys w a)

variable {r l w : ℕ}

/-- Null writes are suppressed. The sentinel is still read. -/
def modify (w : ℕ) (a : Word) : Traffic :=
  fetch w a ;; if isZero a then .nil else put w a

def accesses (w : ℕ) (u : Physical r l) : Act r → Traffic
  | .fresh _ => put w (inc u.top)
  | .peek _ i | .follow _ i _ => fetch w (u.ptr i)
  | .poke i _ | .link i _ _ => modify w (u.ptr i)
  | _ => .nil

/-- No fair bit is included here. Only an admitted draw with a present
input bit appends the coin event, immediately before choosing a successor. -/
def body (w : ℕ) (u : Physical r l) : Op r l → Traffic
  | .act a _ => accesses w u a
  | _ => .nil

def check (w : ℕ) : Traffic := .repeat 8 (sweep w)

/-- Two additional comparisons and zero scans, one subtract / select /
shift pass group per dividend bit, then copying or rejecting the result. -/
def verifier (w : ℕ) (n : ℕ) : Traffic := .repeat (n+1) (check w)

def finish (w : ℕ) (u : Physical r l) : Op r l → Traffic
  | .answer => verifier w u.input.length
  | _ => .nil

def sweepMax (r w : ℕ) : ℕ := (w+1) * (128 * (1 + scratch r w))
def slotMax (r w : ℕ) : ℕ := slot w * (sweepMax r w + (1 + (3*w+1)))
def clearMax (r w : ℕ) : ℕ := 8 * sweepMax r w + slotMax r w
def stepMax (r w : ℕ) : ℕ := 8 * sweepMax r w + (2 * slotMax r w + 1)

/-- Cubic in w at fixed r, with one slot of cleanup reserved per step. -/
def D (r w : ℕ) : ℕ := stepMax r w + clearMax r w

/-- Input, cleanup of the initial slots, terminal verification and probe.
This is a polynomial even when the body makes no progress. -/
def Q (r b j g : ℕ) : ℕ :=
  let w := b+j+g+1
  (r+w+1) * (8 * sweepMax r w) + (b+j+1) * clearMax r w +
    (b+j+1) * clearMax r w + (b+1) * (8 * sweepMax r w)

theorem D_pos (r w : ℕ) : 0 < D r w := by unfold D stepMax; omega

theorem sweep_le (r w : ℕ) : (sweep w).price r w ≤ sweepMax r w := by
  have h : (scratch r w).size ≤ scratch r w := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [sweep,Traffic.price,sweepMax]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _))

theorem check_le (r w : ℕ) : (check w).price r w ≤ 8 * sweepMax r w :=
  Nat.mul_le_mul_left _ (sweep_le r w)

theorem transfer_le (r w : ℕ) (store : Bool) (a : Word) (ha : a.length = w) :
    (transfer w store (keys w a)).price r w ≤ slotMax r w := by
  have aux : ∀ is : List ℕ, (∀ i ∈ is, i.size ≤ 3*w+1) →
      (transfer w store is).price r w ≤ is.length * (sweepMax r w + (1 + (3*w+1))) := by
    intro is
    induction is with
    | nil => simp [transfer,Traffic.price]
    | cons i is ih =>
      intro bound
      have head := bound i List.mem_cons_self
      have tail := ih (fun j h => bound j (List.mem_cons_of_mem _ h))
      rw [transfer,Traffic.price,Traffic.price,Traffic.price,List.length_cons,Nat.succ_mul]
      have := sweep_le r w
      omega
  unfold slotMax
  rw [← keys_length w a]
  apply aux
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact addr_width ha j

@[simp] theorem transfer_draws (w : ℕ) (store : Bool) (is : List ℕ) :
    (transfer w store is).draws = 0 := by
  induction is <;> simp [transfer,Traffic.draws,sweep, *]

@[simp] theorem check_draws (w : ℕ) : (check w).draws = 0 := by
  simp [check,sweep,Traffic.draws]

@[simp] theorem finish_draws (w : ℕ) (u : Physical r l) (op : Op r l) :
    (finish w u op).draws = 0 := by
  cases op <;> simp [finish,verifier,Traffic.draws]

@[simp] theorem body_draws (w : ℕ) (u : Physical r l) (op : Op r l) :
    (body w u op).draws = 0 := by
  cases op with
  | act a j =>
    cases a <;> simp [body,accesses,modify,put,fetch,Traffic.draws] <;>
      split <;> simp [Traffic.draws]
  | _ => rfl

theorem finish_le {N : ℕ} {s : State r l} {u : Physical r l} (h : Sim w s u)
    (v : Valid s N) (op : Op r l) :
    (finish w u op).price r w ≤ (N.size+1) * (8 * sweepMax r w) := by
  have eq : u.input.length = N.size := by rw [h.2]; simp [encoded,v.input]
  cases op with
  | answer =>
    rw [finish,verifier,Traffic.price,eq]
    exact Nat.mul_le_mul_left _ (check_le r w)
  | _ => exact Nat.zero_le _

theorem body_le {s : State r l} {u : Physical r l} (h : Sim w s u) (op : Op r l) :
    (body w u op).price r w ≤ 2 * slotMax r w := by
  have ht : (inc u.top).length = w := by rw [h.2]; simp [encoded]
  have hp : ∀ i, (u.ptr i).length = w := by rw [h.2]; simp [encoded]
  have rd (i : Fin r) : (fetch w (u.ptr i)).price r w ≤ slotMax r w :=
    transfer_le r w false _ (hp i)
  have wr (i : Fin r) : (modify w (u.ptr i)).price r w ≤ 2 * slotMax r w := by
    rw [modify,Traffic.price]
    have e := rd i
    have z : (put w (u.ptr i)).price r w ≤ slotMax r w := transfer_le r w true _ (hp i)
    split
    · rw [Traffic.price]; omega
    · omega
  cases op with
  | act a j =>
    cases a with
    | fresh i => exact (transfer_le r w true _ ht).trans (by omega)
    | peek i j | follow i j _ => exact (rd j).trans (by omega)
    | poke i _ | link i _ _ => exact wr i
    | _ => exact Nat.zero_le _
  | _ => exact Nat.zero_le _

end BitXHeap
