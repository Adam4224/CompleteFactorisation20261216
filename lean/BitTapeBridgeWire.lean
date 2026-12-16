module

public import BitTapePrivateCaptureData
public import BitTapePackQueueData
public import BitTapePackOnce
public import BitTapeSupplyBlock
public import BitTapeMove
public import BitTapeChoice

@[expose] public section

/-! Physical handoff from one resident probe packet to the retained
rows and ordered public requests. A terminal factor never enters the
ordered archive. During the private pass, .denoms holds observations.
It is cleared before the supply pass. -/
noncomputable section
namespace BitTape.Bridge
open BitXCode (T num)
open TreeIO (tape width)
open Compact (bin)
open Packing
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200

abbrev Port := Compact.Stack ⊕ Packing.Input
abbrev Mem := Store Port Cell
abbrev Local := Store Compact.Stack Cell

def bank (c : Local) (v : Store Packing.Input Cell) : Mem := Sum.elim c v
def localTapes (c : Local) (clock d flag : L) :=
  Compact.setup (c .x) (c .j) (c .f) clock d flag
def cold (c : Local) (x : T) := bank (localTapes c [] (tape x) []) (fun _=>[])
def loaded (c : Local) (x : T) :=
  bank (localTapes c [] [] []) (supply [] [] [] [] (tape x) [] [] [] [] [])

structure Cargo where
  kept : L
  scalars : L
  start : L
  ctx : L

def mass (h : Cargo) := h.kept.length+h.scalars.length+h.start.length+h.ctx.length

def state (c : Local) (h : Cargo) (obs flag labels pivots d : L) : Mem :=
  bank (localTapes c [] d flag) (supply h.kept pivots h.scalars h.start h.ctx [] [] obs [] labels)

def cargo (x : T) (s : L) (b : Private.Capture.Books) : Cargo := ⟨b.kept,b.scalars,s,tape x⟩
def clearing (c : Local) (h : Cargo) (d : L) := state c h [] [] [] [] d
def direct (c : Local) (d : L) : Mem := bank (localTapes c [] d []) (fun _=>[])

def screen : Link Private.Port Port where
  toSlot
    | .context => some (.inr .ctx)
    | .start => some (.inr .start)
    | .factor => some (.inl .d)
    | .obs => some (.inr .denoms)
    | .kept => some (.inr .kept)
    | .scalars => some (.inr .scalars)
    | .exit => some (.inl .flag)
    | _ => none
  fromSlot
    | .inr .ctx => some .context
    | .inr .start => some .start
    | .inl .d => some .factor
    | .inr .denoms => some .obs
    | .inr .kept => some .kept
    | .inr .scalars => some .scalars
    | .inl .flag => some .exit
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def filterBase : Link Once.Port Port where
  toSlot
    | .x => some (.inr .ctx)
    | .out => some (.inr .mark)
  fromSlot
    | .inr .ctx => some .x
    | .inr .mark => some .out
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def demand : Link Once.Port Port where
  toSlot
    | .x => some (.inr .mark)
    | .out => some (.inr .kept)
  fromSlot
    | .inr .mark => some .x
    | .inr .kept => some .out
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def queue : Link Queue.Port Port where
  toSlot
    | .labels => some (.inr .mark)
    | .ctx => some (.inr .ctx)
    | .pivots => some (.inr .pivots)
    | .result => some (.inl .d)
    | .ok => some (.inl .flag)
  fromSlot
    | .inr .mark => some .labels
    | .inr .ctx => some .ctx
    | .inr .pivots => some .pivots
    | .inl .d => some .result
    | .inl .flag => some .ok
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def distribute : Link Supply.Port Port where
  toSlot
    | none => some (.inr .ctx)
    | some .k => some (.inr .k)
    | some .n => some (.inr .n)
    | some .denoms => some (.inr .denoms)
    | some .raw => some (.inr .raw)
    | some .mark => some (.inr .mark)
    | some .data => some (.inl .clock)
  fromSlot
    | .inr .ctx => some none
    | .inr .k => some (some .k)
    | .inr .n => some (some .n)
    | .inr .denoms => some (some .denoms)
    | .inr .raw => some (some .raw)
    | .inr .mark => some (some .mark)
    | .inl .clock => some (some .data)
    | _ => none
  forward := by rintro (_|i) j h;cases h;rfl;cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def transfer := Block.move (Sum.inl Compact.Stack.d : Port) (.inr .ctx) (by decide)

theorem transfer_exec (c : Local) (x : T) :
    transfer.Exec (cold c x) (loaded c x) (4*width x+7) := by
  have t := Block.move_exec (m:=cold c x) (s:=loaded c x) (a:=tape x)
    (.inl .d) (.inr .ctx) (by decide) rfl rfl rfl rfl
    (by rintro (i|i) h g <;> cases i <;> first | rfl | cases (h rfl) | cases (g rfl))
  rw [TreeIO.tape_len] at t
  exact t

def dropObs := (Block.clear (I:=Port) (.inr .denoms)).seq (Block.clear (.inl .flag))

theorem drop_exec (c : Local) (h : Cargo) (obs flag d : L) :
    dropObs.Exec (state c h obs flag [] [] d) (clearing c h d)
      (obs.length+flag.length+5) := by
  let m := state c h [] flag [] [] d
  have a := Block.clear_exec (m:=state c h obs flag [] [] d) (s:=m) (a:=obs)
    (.inr .denoms) rfl rfl (by rintro (i|i) e <;> cases i <;> first | rfl | cases (e rfl))
  have b := Block.clear_exec (m:=m) (s:=clearing c h d) (a:=flag)
    (.inl .flag) rfl rfl (by rintro (i|i) e <;> cases i <;> first | rfl | cases (e rfl))
  exact (a.seq b).mono (by omega)

def clear := (((Block.clear (I:=Port) (.inr .kept)).seq (Block.clear (.inr .scalars))).seq
  (Block.clear (.inr .start))).seq (Block.clear (.inr .ctx))

theorem clear_exec (c : Local) (h : Cargo) (d : L) :
    clear.Exec (clearing c h d) (direct c d) (mass h+11) := by
  let a := clearing c {h with kept:=[]} d
  let b := clearing c {h with kept:=[],scalars:=[]} d
  let f := clearing c {h with kept:=[],scalars:=[],start:=[]} d
  have u := Block.clear_exec (m:=clearing c h d) (s:=a) (a:=h.kept) (.inr .kept) rfl rfl
    (by rintro (i|i) e <;> cases i <;> first | rfl | cases (e rfl))
  have v := Block.clear_exec (m:=a) (s:=b) (a:=h.scalars) (.inr .scalars) rfl rfl
    (by rintro (i|i) e <;> cases i <;> first | rfl | cases (e rfl))
  have w := Block.clear_exec (m:=b) (s:=f) (a:=h.start) (.inr .start) rfl rfl
    (by rintro (i|i) e <;> cases i <;> first | rfl | cases (e rfl))
  have t := Block.clear_exec (m:=f) (s:=direct c d) (a:=h.ctx) (.inr .ctx) rfl rfl
    (by rintro (i|i) e <;> cases i <;> first | rfl | cases (e rfl))
  exact (((u.seq v).seq w).seq t).mono (by unfold mass;omega)

end BitTape.Bridge
#print axioms BitTape.Bridge.transfer_exec
#print axioms BitTape.Bridge.clear_exec
