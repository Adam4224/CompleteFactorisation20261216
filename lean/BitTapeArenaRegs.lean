module

public import BitTapeArenaStore
public import BitTapeArenaOne

@[expose] public section

namespace BitTape.Arena
variable {r l N : ℕ} {s : BitXHeap.State r l}
open BitXHeap (Valid applyAct logical)
set_option maxHeartbeats 1200000

theorem ptr_change (s : BitXHeap.State r l) (o : List Bool) (i : Fin r) (p : ℕ) :
    bank {s with ptr:=Function.update s.ptr i p} o=changeAt (bank s o) (.ptr i) (tally p) := by
  funext k
  by_cases h : k=.ptr i
  · subst k; rw [changed]; simp [bank]
  rw [other _ h]
  cases k <;> try rfl
  case ptr j => simp [bank,Function.update_of_ne (show j≠i by intro e; exact h (congrArg _ e))]

theorem bit_change (s : BitXHeap.State r l) (o : List Bool) (i : Fin r) (p : Bool) :
    bank {s with bits:=Function.update s.bits i p} o=changeAt (bank s o) (.bit i) (tally p.toNat) := by
  funext k
  by_cases h : k=.bit i
  · subst k; rw [changed]; simp [bank]
  rw [other _ h]
  cases k <;> try rfl
  case bit j => simp [bank,Function.update_of_ne (show j≠i by intro e; exact h (congrArg _ e))]

theorem bit_le (b : Bool) : b.toNat≤1 := by cases b <;> simp

theorem peek_exec (v : Valid s N) (o : List Bool) (i j : Fin r) :
    (readField .tag (.bit i) j (by nofun)).Exec (bank s o)
      (bank (applyAct logical s (.peek i j)) o) (price s.top) := by
  rw [applyAct,bit_change]
  have a := readField_exec (m:=bank s o) (s:=changeAt (bank s o) (.bit i)
    (tally (field s.mem .tag (s.ptr j)))) .tag (.bit i) j (by nofun) (field s.mem .tag)
    (v.ptr j) rfl rfl rfl rfl (changed _ _ _) (fun _ h => (other _ h _).symm)
  apply a.mono
  rw [show bank s o (.bit i)=tally (s.bits i).toNat from rfl,length_tally]
  unfold price
  nlinarith [bound v .tag, v.ptr j, value_le v .tag _ (v.ptr j),bit_le (s.bits i)]

theorem follow_exec (v : Valid s N) (o : List Bool) (i j : Fin r) (b : Bool) :
    (readField (side b) (.ptr i) j (by nofun)).Exec (bank s o)
      (bank (applyAct logical s (.follow i j b)) o) (price s.top) := by
  rw [applyAct,ptr_change]
  have a := readField_exec (m:=bank s o) (s:=changeAt (bank s o) (.ptr i)
    (tally ((s.mem (s.ptr j)).link b))) (side b) (.ptr i) j (by nofun) (field s.mem (side b))
    (v.ptr j) rfl rfl rfl rfl (by rw [changed,field,side_eq]) (fun _ h => (other _ h _).symm)
  apply a.mono
  rw [show bank s o (.ptr i)=tally (s.ptr i) from rfl,length_tally]
  unfold price
  nlinarith [bound v (side b), v.ptr j, v.ptr i, value_le v (side b) _ (v.ptr j)]

theorem move_exec (v : Valid s N) (o : List Bool) (i j : Fin r) :
    (assign (.ptr i) (.ptr j)).Exec (bank s o)
      (bank (applyAct logical s (.move i j)) o) (price s.top) := by
  rw [applyAct,ptr_change]
  apply (assign_exec (m:=bank s o) (s:=changeAt (bank s o) (.ptr i) (tally (s.ptr j)))
    (.ptr i) (.ptr j) (x:=tally (s.ptr i)) rfl rfl rfl (changed _ _ _)
    (fun _ h => (other _ h _).symm)).mono
  simp only [bank,length_tally,price]; nlinarith [v.ptr i,v.ptr j]

theorem copy_exec (s : BitXHeap.State r l) (o : List Bool) (i j : Fin r) :
    (assign (.bit i) (.bit j)).Exec (bank s o)
      (bank (applyAct logical s (.copy i j)) o) (price s.top) := by
  rw [applyAct,bit_change]
  apply (assign_exec (m:=bank s o) (s:=changeAt (bank s o) (.bit i) (tally (s.bits j).toNat))
    (.bit i) (.bit j) (x:=tally (s.bits i).toNat) rfl rfl rfl (changed _ _ _)
    (fun _ h => (other _ h _).symm)).mono
  simp only [bank,length_tally,price]; have := bit_le (s.bits i); have := bit_le (s.bits j)
  have : 1≤(s.top+2)^2 := Nat.one_le_pow _ _ (by omega)
  omega

end BitTape.Arena
#print axioms BitTape.Arena.follow_exec
