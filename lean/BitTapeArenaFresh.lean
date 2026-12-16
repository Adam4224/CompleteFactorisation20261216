module

public import BitTapeArenaRegs

@[expose] public section

namespace BitTape.Arena
open BitXHeap (Valid Heap logical applyAct)
variable {r l N : ℕ} {s : BitXHeap.State r l}
set_option maxHeartbeats 2400000

def increase (s : BitXHeap.State r l) : BitXHeap.State r l :=
  {s with top:=s.top+1,mem:=logical.save s.mem (s.top+1) logical.empty}

theorem extend_field (s : BitXHeap.State r l) (f : Slot) (o : List Bool) :
    bank (increase s) o (.mem f)=table (field s.mem f) s.top ++ [.last] := by
  apply table_extend (field s.mem f) (field (increase s).mem f) s.top
  · intro i hi
    simp [field,increase,logical,Function.update_of_ne (show i≠s.top+1 by omega)]
  · simp only [field,increase,logical,Function.update_self]; cases f <;> rfl

def grow : Block (Stack r) :=
  (((access .tag false .append).seq (access .left false .append)).seq
    (access .right false .append)).seq (once .top (fun _ => .push .mark))

theorem grow_exec (v : Valid s N) (o : List Bool) :
    grow.Exec (bank s o) (bank (increase s) o) (6*((s.top+1)*(s.top+2))+10) := by
  let m := bank s o
  let x := fun f => table (field s.mem f) s.top
  let a := changeAt m (.mem .tag) (x .tag++[.last])
  let b := changeAt a (.mem .left) (x .left++[.last])
  let c := changeAt b (.mem .right) (x .right++[.last])
  have h := extend_exec (m:=m) (x:=x .tag) .tag rfl rfl rfl
  have g := extend_exec (m:=a) (x:=x .left) .left rfl rfl rfl
  have j := extend_exec (m:=b) (x:=x .right) .right rfl rfl rfl
  have u := once_exec (m:=c) (s:=bank (increase s) o) .top (fun _ => .push .mark)
    rfl (by
      intro k ne
      cases k <;> try rfl
      case top => exact False.elim (ne rfl)
      case mem f => rw [extend_field]; cases f <;> rfl)
  apply (((h.seq g).seq j).seq u).mono
  dsimp only [x]
  have := bound v .tag
  have := bound v .left
  have := bound v .right
  omega

def fresh (i : Fin r) := grow.seq (assign (.ptr i) .top)

theorem fresh_exec (v : Valid s N) (o : List Bool) (i : Fin r) :
    (fresh i).Exec (bank s o) (bank (applyAct logical s (.fresh i)) o) (price s.top) := by
  have a := grow_exec v o
  have b := assign_exec (m:=bank (increase s) o) (s:=changeAt (bank (increase s) o) (.ptr i)
    (tally (s.top+1))) (.ptr i) .top (x:=tally (s.ptr i)) (a:=tally (s.top+1)) rfl rfl rfl
    (changed _ _ _) (fun _ h => (other _ h _).symm)
  rw [←ptr_change] at b
  apply (a.seq b).mono
  simp only [length_tally,price]
  nlinarith [v.ptr i]

end BitTape.Arena
#print axioms BitTape.Arena.fresh_exec
