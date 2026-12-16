module

public import BitXHeapArena

@[expose] public section

/-!
Binary watchdog. The terminal probe looks only at the finite label unless
it actually reaches validation. The first access to the body and the first
match on the fair stream occur after the positive-counter test. Both paths
perform the same decrement. The recursive variant `value budget`, the
instruction count, the traffic log and the suffix observation are proof
annotations. They need no extra storage in the machine.
-/
namespace BitXHeap
open BitEpochCostCutoff
set_option autoImplicit false
local infixr:65 " ;; " => Traffic.seq

variable {r l w : ℕ}

/-- The final arena and its extent are kept until the cleanup pass. -/
structure Receipt where
  result : Option ℕ
  tail : Word
  top : Word
  mem : RAM
  used : ℕ
  log : Traffic

def Receipt.bill (a : Receipt) : Bill ℕ := ⟨a.used,a.log.draws,a.result⟩

def Receipt.admit (a : Receipt) (t : Traffic) : Receipt :=
  {a with used := 1+a.used, log := t ;; a.log}

def quit (w : ℕ) (u : Physical r l) (bits : Word) (op : Op r l) (a : Option ℕ) : Receipt :=
  ⟨a,bits,u.top,u.mem,0,check w ;; finish w u op⟩

def probe (u : Physical r l) : Op r l → Option (Option ℕ)
  | .fail => some none
  | .answer => some (u.out.finish u.input)
  | _ => none

def probeNext : Instruction (Physical r l) ℕ → Option (Option ℕ)
  | .halt a => some a
  | _ => none

theorem probe_eq (w : ℕ) (P : Program r l) (u : Physical r l) :
    probe u (P.code u.pc) = probeNext (next w P u) := by
  unfold next
  cases P.code u.pc <;> rfl

def execute (w : ℕ) (P : Program r l) (budget : Word) (u : Physical r l) (bits : Word) :
    Receipt :=
  let op := P.code u.pc
  match probe u op with
  | some a => quit w u bits op a
  | none =>
    if _h : isZero budget then quit w u bits op none
    else
      let left := dec budget
      match next w P u with
      | .halt a => quit w u bits op a
      | .work _ v => (execute w P left v bits).admit (check w ;; body w u op)
      | .fair _ v z => match bits with
        | [] => quit w u bits op none
        | b :: bs =>
          (execute w P left (if b then z else v) bs).admit (check w ;; .coin)
termination_by value budget
decreasing_by all_goals exact dec_lt budget _h

theorem execute_zero (w : ℕ) (P : Program r l) (u : Physical r l) (bits : Word) :
    execute w P (encode w 0) u bits =
      quit w u bits (P.code u.pc) (match next w P u with | .halt a => a | _ => none) := by
  rw [execute]
  simp only [probe_eq w]
  cases next w P u <;> simp [probeNext,zero_encode (by positivity : 0 < 2^w)]

theorem execute_succ {f : ℕ} (room : f+1 < 2^w) (P : Program r l)
    (u : Physical r l) (bits : Word) :
    execute w P (encode w (f+1)) u bits =
      let op := P.code u.pc
      match next w P u with
      | .halt a => quit w u bits op a
      | .work _ v => (execute w P (encode w f) v bits).admit (check w ;; body w u op)
      | .fair _ v z => match bits with
        | [] => quit w u bits op none
        | b :: bs =>
          (execute w P (encode w f) (if b then z else v) bs).admit (check w ;; .coin) := by
  rw [execute]
  simp only [probe_eq w]
  cases next w P u <;> simp [probeNext,zero_encode room,dec_encode room]

/-- Pathwise simulation, including the exact observation of a finite word
which is too short for the next draw. -/
structure Agrees (r w b t : ℕ) (bits : Word) (bill : Bill ℕ) (a : Receipt) : Prop where
  same : a.bill = bill
  tail : a.tail = bits.drop bill.draws
  space : ∃ n ≤ t + bill.paid, a.top = encode w n
  price : a.log.price r w ≤ (bill.paid+1) * stepMax r w + (b+1) * (8 * sweepMax r w)

variable {N : ℕ} {s : State r l} {u : Physical r l}

theorem agree_quit (sim : Sim w s u) (v : Valid s N) (bits : Word) (op : Op r l)
    (a : Option ℕ) :
    Agrees r w N.size s.top bits ⟨0,0,a⟩ (quit w u bits op a) := by
  have top : u.top = encode w s.top := by rw [sim.2]; rfl
  refine ⟨by simp [quit,Receipt.bill,Traffic.draws],rfl,⟨s.top,le_rfl,top⟩,?_⟩
  simp only [quit,Traffic.price,Nat.zero_add,Nat.one_mul]
  exact Nat.add_le_add ((check_le _ _).trans (Nat.le_add_right _ _)) (finish_le sim v op)

theorem Agrees.admit {b t t' : ℕ} {bits : Word} {bill : Bill ℕ} {a : Receipt}
    (h : Agrees r w b t' bits bill a) (space : t' ≤ t+1) (tr : Traffic)
    (cost : tr.price r w ≤ stepMax r w) (pre : Word) (draws : tr.draws = pre.length) :
    Agrees r w b t (pre ++ bits) ⟨1+bill.paid,pre.length+bill.draws,bill.result⟩
      (a.admit tr) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← h.same]
    simp [Receipt.admit,Receipt.bill,Traffic.draws,draws]
  · simp only [Receipt.admit,h.tail,← List.drop_drop,List.drop_left]
  · obtain ⟨n,le,eq⟩ := h.space
    exact ⟨n,by simp only []; omega,eq⟩
  · simp only [Receipt.admit,Traffic.price]
    rw [show 1 + bill.paid + 1 = (bill.paid + 1) + 1 by omega,Nat.succ_mul]
    have := h.price
    omega

theorem simulate (P : Program r l) (f : ℕ) (bits : Word) (sim : Sim w s u) (v : Valid s N)
    (room : s.top + f + 1 < 2^w) (input : N.size < 2^w) :
    Agrees r w N.size s.top bits (run (step P) f f s bits)
      (execute w P (encode w f) u bits) := by
  induction f generalizing s u bits with
  | zero =>
    have eq := sim.step v (by omega) input P
    rw [execute_zero,run]
    cases es : step P s <;> cases eu : next w P u <;>
      simp only [es,eu,Matches] at eq ⊢
    · subst_vars; exact agree_quit sim v _ _ _
    all_goals exact agree_quit sim v _ _ _
  | succ f ih =>
    have eq := sim.step v (by omega) input P
    have valid := v.step P
    have unit := step_unit P s
    rw [execute_succ (by omega),run]
    cases es : step P s with
    | halt a =>
      cases eu : next w P u <;> simp only [es,eu,Matches] at eq ⊢
      subst_vars
      exact agree_quit sim v _ _ _
    | work e s' =>
      simp only [es] at unit valid
      rw [unit]
      cases eu : next w P u <;> simp only [es,eu,Matches,Nat.zero_add,Nat.succ_sub_one,
        Nat.succ_le_succ_iff,Nat.zero_le,ite_true] at eq ⊢
      have tail := ih bits eq valid.1 (by have := valid.2; omega)
      have price : (check w ;; body w u (P.code u.pc)).price r w ≤ stepMax r w :=
        Nat.add_le_add (check_le _ _) (Nat.le_succ_of_le (body_le sim _))
      simpa only [List.nil_append,List.length_nil,Nat.zero_add] using
        tail.admit valid.2 _ price [] (by simp [Traffic.draws])
    | fair e s₀ s₁ =>
      simp only [es] at unit valid
      rw [unit]
      cases eu : next w P u <;> simp only [es,eu,Matches,Nat.zero_add,Nat.succ_sub_one,
        Nat.succ_le_succ_iff,Nat.zero_le,ite_true] at eq ⊢
      cases bits with
      | nil => exact agree_quit sim v _ _ _
      | cons b bs =>
        have price : (check w ;; .coin).price r w ≤ stepMax r w :=
          Nat.add_le_add (check_le _ _) (Nat.le_add_left _ _)
        cases b
        · have tail := ih bs eq.1 valid.1.1 (by have := valid.1.2; omega)
          exact tail.admit valid.1.2 _ price [false] (by simp [Traffic.draws])
        · have tail := ih bs eq.2 valid.2.1 (by have := valid.2.2; omega)
          exact tail.admit valid.2.2 _ price [true] (by simp [Traffic.draws])

end BitXHeap
