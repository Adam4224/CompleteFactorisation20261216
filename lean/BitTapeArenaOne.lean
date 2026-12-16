module

public import BitTapeArenaIO
public import BitTapeSweep

@[expose] public section

namespace BitTape.Arena
variable {r l : ℕ}
open BitXHeap (State Act applyAct logical)
set_option maxHeartbeats 1800000

def onlyAt (i : Stack r) (c : Cmd Cell) (j : Stack r) : Cmd Cell := if j=i then c else .stay

def onceRule (i : Stack r) (f : View (Stack r) Cell → Cmd Cell) : Rule (Stack r) Cell Bool
  | false,h => (true,onlyAt i (f h))
  | true,_ => (true,fun _ => .stay)

def once (i : Stack r) (f : View (Stack r) Cell → Cmd Cell) :=
  (Sweep.identity _).call (onceRule i f) false true (fun _ => rfl)

theorem once_exec (i : Stack r) (f : View (Stack r) Cell → Cmd Cell)
    {m s : Store (Stack r) Cell}
    (eq : (f (peek m)).act (m i)=s i) (same : ∀ j, j≠i → m j=s j) :
    (once i f).Exec m s 1 := by
  have h : Runs (onceRule i f) false m true s 1 := Runs.one rfl (by
    intro j
    change (onlyAt i _ j).act _=_
    by_cases p : j=i
    · subst j; simpa [onlyAt] using eq
    · simp [onlyAt,p,Cmd.act,same j p])
  exact (Sweep.identity _).invoke (fun _ => rfl) h (fun _ => rfl) (fun _ => rfl) (by intro j e; cases e)

def nop : Block (Stack r) := once .tmp (fun _ => .stay)
theorem nop_exec (m : Store (Stack r) Cell) : nop.Exec m m 1 :=
  once_exec .tmp _ rfl (by intros; rfl)

def putBit (b : Bool) : Cmd Cell := if b then .push .mark else .stay

theorem putBit_act (b : Bool) : (putBit b).act []=tally b.toNat := by cases b <;> rfl

def setBit (i : Fin r) (b : Bool) : Block (Stack r) :=
  (Block.clear (.bit i)).seq (once (.bit i) (fun _ => putBit b))

theorem setBit_exec (s : BitXHeap.State r l) (o : List Bool) (i : Fin r) (b : Bool) :
    (setBit i b).Exec (bank s o) (bank (applyAct logical s (.set i b)) o) 5 := by
  have a := clean (m:=bank s o) (i:=.bit i) rfl
  have c := once_exec (.bit i) (fun _ => putBit b) (m:=changeAt (bank s o) (.bit i) [])
    (s:=bank (applyAct logical s (.set i b)) o)
    (by rw [changed,putBit_act]; simp [bank,applyAct]) (by
      intro j h
      rw [other _ h]
      cases j <;> try rfl
      case bit k =>
        simp [bank,applyAct,Function.update_of_ne (show k≠i by intro e; exact h (e ▸ rfl))])
  apply (a.seq c).mono
  change (tally (s.bits i).toNat).length+2+1+1≤5
  cases s.bits i <;> simp

def sendBit (j : Fin r) : Block (Stack r) :=
  once .emit (fun v => .push (.bit (v (.bit j)).isSome))

theorem isBit (b : Bool) : (tally b.toNat).head?.isSome=b := by cases b <;> rfl

theorem sendBit_exec (s : BitXHeap.State r l) (o : List Bool) (j : Fin r) :
    (sendBit j).Exec (bank s o) (bank (applyAct logical s (.emit j)) (s.bits j::o)) 1 := by
  apply once_exec
  · change Cell.bit (tally (s.bits j).toNat).head?.isSome :: bits o=_
    rw [isBit]; rfl
  · intro k h; cases k <;> first | rfl | cases (h rfl)

end BitTape.Arena
#print axioms BitTape.Arena.sendBit_exec
