module

public import BitTapeArenaWalk
public import BitTapeSubcall

@[expose] public section

/-! An exact instruction cutoff. The gate checks the opcode before
deciding whether a fuel symbol is required. The exit instruction
always remains available. No bit is requested on exhaustion. -/
namespace BitTape.Arena.Meter
open BitXHeap (Program Op)
variable {r l : ℕ} {P : Program r l}
set_option maxHeartbeats 2500000

abbrev Port (r : ℕ) := Option (Stack r)
abbrev PC (l : ℕ) := Fin l × Bool

def load {α : Type} (x : α) (m : Stack r → α) : Port r → α
  | none => x
  | some i => m i

def filled (f : ℕ) (m : Store (Stack r) Cell) : Store (Port r) Cell := load (tally f) m

def link : Link (Stack r) (Port r) where
  toSlot i := some (some i)
  fromSlot := id
  forward := by intro i j h; cases h; rfl
  backward := by intro j i h; cases h; rfl

theorem lift_run {B : Block (Stack r)} {m s : Store (Stack r) Cell} {k : ℕ}
    (f : ℕ) (h : B.Exec m s k) : (link.subcall B).Exec (filled f m) (filled f s) k :=
  link.subrun h (fun _ => rfl) (fun _ => rfl) (by intro j hj; cases j <;> first | rfl | cases hj)

def endBit : Op r l → Option Bool
  | .fail => some false
  | .answer => some true
  | _ => none

def stop (b : Bool) := load (r:=r) (Cmd.stay : Cmd Cell)
  (onlyAt (if b then .status else .flag) (.push (.bit b)))

def gate (q : Fin l) (op : Op r l) (v : View (Port r) Cell) :
    Option (PC l) × (Port r → Cmd Cell) :=
  match endBit op with
  | some b => (none, stop b)
  | none => if (v none).isSome then (some (q,true),load .pop idle) else (none,stop false)

def entry (q : Fin l) : PC l := (q,false)

def ctrl (P : Program r l) : Flow (Port r) (PC l) where
  code
    | (_,false) => link.subcall nop
    | (q,true) => link.subcall (code (P.code q))
  branch
    | (q,false),v => (false,fun _ => gate q (P.code q) v)
    | (q,true),v =>
      let a := branch (P.code q) (fun i => v (some i))
      (a.1,fun b => ((a.2 b).1.map entry,load .stay (a.2 b).2))

theorem enter (P : Program r l) (q : Fin l) (m : Store (Stack r) Cell) (f : ℕ)
    (h : endBit (P.code q)=none) :
    (ctrl P).Path (some (entry q)) (filled (f+1) m) (some (q,true)) (filled f m) [] 2 := by
  apply (ctrl P).go (q:=entry q) (y:=filled (f+1) m) (lift_run (f+1) (nop_exec m)) _ rfl
  · rintro (_|i) <;> simp only [ctrl,entry,gate,h] <;> rfl
  · simp only [ctrl,entry,gate,h]; rfl

theorem exit (P : Program r l) (s : BitXHeap.State r l) (o : List Bool) (f : ℕ) (b : Bool)
    (h : endBit (P.code s.pc)=some b ∨ (endBit (P.code s.pc)=none ∧ f=0 ∧ b=false)) :
    (ctrl P).Path (some (entry s.pc)) (filled f (bank s o)) none
      (filled f (stoppedBank s o b)) [] 2 := by
  apply (ctrl P).go (q:=entry s.pc) (y:=filled f (bank s o)) (lift_run f (nop_exec (bank s o))) _ rfl
  · rintro (_|i)
    · rcases h with h|⟨h,rfl,rfl⟩ <;> simp only [ctrl,entry,gate,h] <;> rfl
    · rcases h with h|⟨h,rfl,rfl⟩
      · cases b <;> cases i <;> simp only [ctrl,entry,gate,h] <;> rfl
      · cases i <;> simp only [ctrl,entry,gate,h] <;> rfl
  · rcases h with h|⟨h,rfl,rfl⟩ <;> simp only [ctrl,entry,gate,h]; rfl

end BitTape.Arena.Meter
#print axioms BitTape.Arena.Meter.exit
