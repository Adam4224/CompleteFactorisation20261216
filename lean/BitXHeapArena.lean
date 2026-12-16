module

public import BitXHeapPrice

@[expose] public section

/-! The initialization visits only the sentinel and actual input slots.
Cleanup walks down from the last live slot, also on timeout, and overwrites
all the addressed cells. The variant in the termination proof is ghost
data. The loop itself uses a binary zero test and ripple decrement. -/
namespace BitXHeap
set_option autoImplicit false

local infixr:65 " ;; " => Traffic.seq

def mountSlots (w : ℕ) : List Word → Traffic
  | [] => .nil
  | a :: xs => check w ;; put w a ;; mountSlots w xs

def mount (r w b j : ℕ) : Traffic :=
  .repeat (r+w+1) (check w) ;; mountSlots w (counter (b+j+1) (encode w 0))

@[simp] theorem mount_draws (r w b j : ℕ) : (mount r w b j).draws = 0 := by
  have aux (xs : List Word) : (mountSlots w xs).draws = 0 := by
    induction xs <;> simp [mountSlots,Traffic.draws,put, *]
  simp [mount,Traffic.draws,aux]

theorem mount_le (r w b j : ℕ) :
    (mount r w b j).price r w ≤ (r+w+1)*(8 * sweepMax r w) + (b+j+1)*clearMax r w := by
  have aux (n : ℕ) (a : Word) (h : a.length = w) :
      (mountSlots w (counter n a)).price r w ≤ n * clearMax r w := by
    induction n generalizing a with
    | zero => simp [counter,mountSlots,Traffic.price]
    | succ n ih =>
      rw [counter,mountSlots,Traffic.price,Traffic.price,Nat.succ_mul]
      have wp : (put w a).price r w ≤ slotMax r w := transfer_le r w true a h
      have cp := check_le r w
      have tail := ih (inc a) (by simpa)
      rw [clearMax] at tail ⊢
      omega
  rw [mount,Traffic.price,Traffic.price]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (check_le _ _)) (aux _ _ (encode_length _ _))

theorem dec_lt (x : Word) (h : ¬isZero x = true) : value (dec x) < value x := by
  have pos := mt (isZero_eq x).mpr h
  have e := encode_value x
  have cap := value_bound x
  generalize value x = n at e cap pos ⊢
  cases n with
  | zero => contradiction
  | succ n =>
    have z := dec_encode cap
    rw [e] at z
    rw [z,value_encode (by omega : n < 2^x.length)]
    omega

def eraseSlot (w : ℕ) (a : Word) (m : RAM) : RAM :=
  write (keys w a) (List.replicate (slot w) false) m

theorem eraseSlot_eq {w i : ℕ} {a : Word} (hi : i ∈ keys w a) (m : RAM) :
    eraseSlot w a m i = false := by
  have eq : (keys w a).map (eraseSlot w a m) = List.replicate (slot w) false :=
    read_write (keys_nodup _ _) (by simp) m
  have h := List.mem_map_of_mem (f := eraseSlot w a m) hi
  rw [eq] at h
  exact (List.mem_replicate.mp h).2

/-- Final slot 0 is wiped too. -/
def clear (w : ℕ) (a : Word) (m : RAM) : RAM × Traffic :=
  let m' := eraseSlot w a m
  let scan := check w ;; put w a
  if _h : isZero a then (m',scan)
  else
    let t := clear w (dec a) m'
    (t.1,scan ;; t.2)
termination_by value a
decreasing_by exact dec_lt a _h

theorem clear_zero (w : ℕ) (m : RAM) :
    clear w (encode w 0) m = (eraseSlot w (encode w 0) m,check w ;; put w (encode w 0)) := by
  rw [clear]
  simp [zero_encode (by positivity : 0 < 2^w)]

theorem clear_succ {w n : ℕ} (h : n+1 < 2^w) (m : RAM) :
    clear w (encode w (n+1)) m =
      let a := encode w (n+1)
      let t := clear w (encode w n) (eraseSlot w a m)
      (t.1,(check w ;; put w a) ;; t.2) := by
  rw [clear]
  simp [zero_encode h,dec_encode h]

theorem clear_outside {w n i : ℕ} (cap : n < 2^w) (m : RAM)
    (hi : ∀ a ≤ n, i ∉ keys w (encode w a)) :
    (clear w (encode w n) m).1 i = m i := by
  induction n generalizing m with
  | zero => rw [clear_zero]; exact write_else (hi _ le_rfl) _ _
  | succ n ih =>
    rw [clear_succ cap]
    exact (ih (by omega) _ (fun a ha => hi a (by omega))).trans (write_else (hi _ le_rfl) _ _)

theorem clear_inside {w n i a : ℕ} (cap : n < 2^w) (m : RAM)
    (ha : a ≤ n) (hi : i ∈ keys w (encode w a)) :
    (clear w (encode w n) m).1 i = false := by
  induction n generalizing m with
  | zero =>
    have e : a = 0 := by omega
    subst a
    rw [clear_zero]
    exact eraseSlot_eq hi _
  | succ n ih =>
    rw [clear_succ cap]
    by_cases e : a = n+1
    · subst a
      have out : ∀ j ≤ n, i ∉ keys w (encode w j) := by
        intro j hj
        exact keys_disjoint (by rw [value_encode cap,value_encode (by omega : j < 2^w)]; omega)
          _ hi
      exact (clear_outside (by omega) _ out).trans (eraseSlot_eq hi _)
    · exact ih (by omega) _ (by omega)

theorem clear_account {w n : ℕ} (r : ℕ) (cap : n < 2^w) (m : RAM) :
    (clear w (encode w n) m).2.draws = 0 ∧
    (clear w (encode w n) m).2.price r w ≤ (n+1)*clearMax r w := by
  have each (j : ℕ) :
      (check w ;; put w (encode w j)).price r w ≤ clearMax r w :=
    Nat.add_le_add (check_le _ _) (transfer_le _ _ _ _ (encode_length _ _))
  induction n generalizing m with
  | zero =>
    rw [clear_zero,Nat.one_mul]
    exact ⟨by simp [Traffic.draws,put],each 0⟩
  | succ n ih =>
    obtain ⟨draws,price⟩ := ih (by omega) (eraseSlot w (encode w (n+1)) m)
    rw [clear_succ cap,Nat.succ_mul]
    refine ⟨by simp [Traffic.draws,put,draws],?_⟩
    rw [Nat.add_comm ((n+1)*clearMax r w)]
    exact Nat.add_le_add (each _) price

/-- Physical pointer and bit-address bounds at the width used in X. -/
def width (N k f : ℕ) : ℕ := N.size + k.size + f.size + 1

theorem width_room (N k f : ℕ) : N.size + k.size + f + 1 < 2 ^ width N k f := by
  let t := N.size + k.size + f.size
  have a : N.size + k.size < 2^t :=
    lt_of_le_of_lt (by unfold t; omega : N.size + k.size ≤ t) Nat.lt_two_pow_self
  have b : f < 2^t := Nat.size_le.mp (by unfold t; omega)
  change _ < 2^(t+1)
  rw [pow_succ]
  omega

theorem cells_le (w n : ℕ) : stride w * (n+1) ≤ (4*w+2)*(n+1) :=
  Nat.mul_le_mul_right _ (by have := stride_le w; unfold slot at this; omega)

end BitXHeap
