module

public import BitTapeArenaEqual

@[expose] public section

namespace BitTape.Arena
open BitXHeap (Valid Act Op Program Output logical applyAct)
variable {r l N : ℕ} {s : BitXHeap.State r l}
set_option maxHeartbeats 2500000

def act : Act r → Block (Stack r)
  | .skip => nop
  | .set i b => setBit i b
  | .copy i j => assign (.bit i) (.bit j)
  | .move i j => assign (.ptr i) (.ptr j)
  | .clear i => Block.clear (.ptr i)
  | .fresh i => fresh i
  | .peek i j => readField .tag (.bit i) j (by nofun)
  | .poke i j => writeField .tag i (.bit j) (by nofun)
  | .follow i j b => readField (side b) (.ptr i) j (by nofun)
  | .link i j b => writeField (side b) i (.ptr j) (by nofun)
  | .emit i => sendBit i

def transcript (s : BitXHeap.State r l) (o : List Bool) : Prop :=
  s.out=o.reverse.foldl Output.push (Output.blank s.input.length)

def recordOut (s : BitXHeap.State r l) (o : List Bool) : Act r → List Bool
  | .emit i => s.bits i::o
  | _ => o

theorem transcript.act_ok {o : List Bool} (h : transcript s o) (a : Act r) :
    transcript (applyAct logical s a) (recordOut s o a) := by
  cases a <;> try exact h
  case emit i =>
    unfold transcript at *
    change s.out.push (s.bits i) = (s.bits i::o).reverse.foldl _ (Output.blank s.input.length)
    rw [List.reverse_cons,List.foldl_append,←h]
    rfl

theorem recordOut_length (s : BitXHeap.State r l) (o : List Bool) (a : Act r) :
    (recordOut s o a).length≤o.length+1 := by cases a <;> simp [recordOut]

theorem price_min (t : ℕ) : 5≤price t := by
  have := Nat.one_le_pow 2 (t+2) (by omega)
  unfold price; omega

theorem act_exec (v : Valid s N) (o : List Bool) (a : Act r) :
    (act a).Exec (bank s o) (bank (applyAct logical s a) (recordOut s o a)) (price s.top) := by
  have min := price_min s.top
  cases a with
  | skip => exact (nop_exec (bank s o)).mono (by omega)
  | set i b => exact (setBit_exec s o i b).mono min
  | copy i j => exact copy_exec s o i j
  | move i j => exact move_exec v o i j
  | clear i =>
    rw [applyAct,ptr_change]
    apply (clean (i:=.ptr i) (m:=bank s o) (x:=tally (s.ptr i)) rfl).mono
    rw [length_tally]; unfold price; nlinarith [v.ptr i]
  | fresh i => exact fresh_exec v o i
  | peek i j => exact peek_exec v o i j
  | poke i j => exact poke_exec v o i j
  | follow i j b => exact follow_exec v o i j b
  | link i j b => exact link_exec v o i j b
  | emit i => exact (sendBit_exec s o i).mono (by omega)

def code : Op r l → Block (Stack r)
  | .act a _ => act a
  | .equal i j _ _ => Equal.compare i j
  | .draw i _ => Block.clear (.bit i)
  | _ => nop

def idle : Stack r → Cmd Cell := fun _ => .stay

def branch : Op r l → View (Stack r) Cell → Bool × (Bool → Option (Fin l) × (Stack r → Cmd Cell))
  | .act _ next,_ => (false, fun _ => (some next,idle))
  | .test i z o,v => (false, fun _ => (some (if (v (.bit i)).isSome then o else z),idle))
  | .equal _ _ n y,v =>
    (false,fun _ => (some (if (v .flag).isSome then y else n),onlyAt .flag .pop))
  | .draw i next,_ => (true,fun b => (some next,onlyAt (.bit i) (putBit b)))
  | .fail,_ => (false,fun _ => (none,onlyAt .flag (.push (.bit false))))
  | .answer,_ => (false,fun _ => (none,onlyAt .status (.push (.bit true))))

def flow (P : Program r l) : Flow (Stack r) (Fin l) :=
  ⟨fun q => code (P.code q),fun q => branch (P.code q)⟩

end BitTape.Arena
#print axioms BitTape.Arena.act_exec
