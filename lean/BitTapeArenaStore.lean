module

public import BitTapeArenaIO

@[expose] public section

namespace BitTape.Arena
variable {r l N : ℕ}
open BitXHeap (Node Heap Valid applyAct logical)
set_option maxHeartbeats 2000000

def price (t : ℕ) := 100*(t+2)^2
def field (m : Heap) (f : Slot) := fun i => value f (m i)

variable {s : BitXHeap.State r l}

theorem value_le (v : Valid s N) (f : Slot) (a : ℕ) (le : a≤s.top) :
    field s.mem f a ≤ s.top+1 := by
  cases f
  · change (s.mem a).bit.toNat ≤ _
    cases (s.mem a).bit <;> simp
  · exact Nat.le_succ_of_le (v.mem a le false)
  · exact Nat.le_succ_of_le (v.mem a le true)

theorem bound (v : Valid s N) (f : Slot) :
    (table (field s.mem f) s.top).length ≤ (s.top+1)*(s.top+2) :=
  table_bound _ _ _ (value_le v f)

theorem keep_store (m : Heap) (a : ℕ) (n : Node ℕ) (k : ℕ)
    (h : k≠a ∨ a=0) : logical.store m a n k=m k := by
  by_cases p : a=0
  · simp [BitXHeap.Ops.store,logical,p]
  · simp [BitXHeap.Ops.store,logical,p,Function.update_of_ne (h.resolve_right p)]

theorem at_store (m : Heap) (a : ℕ) (n : Node ℕ) (ne : a≠0) :
    logical.store m a n a=n := by simp [BitXHeap.Ops.store,logical,ne]

theorem write_exec (v : Valid s N) (o : List Bool) (f : Slot) (i : Fin r) (j : Stack r)
    (dj : j≠.data) (aj : j≠.addr) (n : Node ℕ) (d : ℕ)
    (mj : bank s o j=tally d) (small : d≤s.top+1)
    (new : value f n=d) (old : ∀ k, k≠f → value k n=value k (s.mem (s.ptr i))) :
    (writeField f i j dj).Exec (bank s o)
      (bank {s with mem:=logical.store s.mem (s.ptr i) n} o) (price s.top) := by
  have h := writeField_exec (m:=bank s o) (s:=bank {s with mem:=logical.store s.mem (s.ptr i) n} o)
    f i j dj aj (field s.mem f) (field (logical.store s.mem (s.ptr i) n) f) (v.ptr i)
    (d:=d) (by intro e; unfold field; rw [at_store _ _ _ e,new])
    (by intro k _ e; unfold field; rw [keep_store _ _ _ _ e])
    rfl rfl mj rfl rfl rfl (by
      intro k ne
      cases k <;> try rfl
      case mem u =>
        apply table_ext
        intro a _
        dsimp only
        by_cases e : a=s.ptr i ∧ s.ptr i≠0
        · rw [e.1,at_store _ _ _ e.2,old u (by intro p; exact ne (congrArg _ p))]
        · rw [keep_store s.mem (s.ptr i) n a (by omega)])
  apply h.mono
  unfold price
  nlinarith [bound v f,v.ptr i]

theorem poke_exec (v : Valid s N) (o : List Bool) (i j : Fin r) :
    (writeField .tag i (.bit j) (by nofun)).Exec (bank s o)
      (bank (applyAct logical s (.poke i j)) o) (price s.top) :=
  write_exec v o .tag i (.bit j) (by nofun) (by nofun)
    {s.mem (s.ptr i) with bit:=s.bits j} (s.bits j).toNat rfl
    (by cases s.bits j <;> simp) rfl (by intro k h; cases k <;> first | rfl | cases (h rfl))

theorem link_exec (v : Valid s N) (o : List Bool) (i j : Fin r) (b : Bool) :
    (writeField (side b) i (.ptr j) (by nofun)).Exec (bank s o)
      (bank (applyAct logical s (.link i j b)) o) (price s.top) := by
  apply write_exec v o (side b) i (.ptr j) (by nofun) (by nofun)
    {s.mem (s.ptr i) with link:=Function.update (s.mem (s.ptr i)).link b (s.ptr j)}
    (s.ptr j) rfl (Nat.le_succ_of_le (v.ptr j))
  · rw [side_eq]; exact Function.update_self _ _ _
  · intro k h
    cases k <;> cases b <;> first | rfl | cases (h rfl)

end BitTape.Arena
#print axioms BitTape.Arena.link_exec
