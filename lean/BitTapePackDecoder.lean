module

public import BitTapePackReader

@[expose] public section

/-! The local call returns a cell list and the next short state. Its
five possible cell codes are unary trees of depth at most four. The
codes for bits coincide with the existing Boolean representation. -/
namespace BitTape.Packing.Walk
open BitXCode (T num)
open BitTape.TreeIO (width tape)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 60000

def glyph : Cell → T
  | .bit b => .bit b
  | .mark => .pair (.bit true) .nil
  | .sep => .pair (.pair (.bit true) .nil) .nil
  | .last => .pair (.pair (.pair (.bit true) .nil) .nil) .nil

def cells : L → T
  | [] => .nil
  | c::cs => .pair (glyph c) (cells cs)

theorem cells_bits (xs : List Bool) : cells (bits xs)=.bits xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg (T.pair (.bit b)) ih

theorem cells_length (cs : L) : width (cells cs) ≤ 10*cs.length+1 := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    have l : width (glyph c) ≤ 9 := by cases c <;> first | decide | rename_i b; cases b <;> decide
    rw [cells,TreeIO.pair_width,List.length_cons]
    omega

inductive State where
  | pair | item | count (c : Cell) | skip (c : Cell) | done
  deriving DecidableEq
instance : Fintype State := ⟨{.pair,.item,.done,.count (.bit false),.count (.bit true),
    .count .mark,.count .sep,.count .last,.skip (.bit false),.skip (.bit true),.skip .mark,
    .skip .sep,.skip .last},by
  intro i;cases i <;> first | decide | rename_i c; cases c <;> first | decide | rename_i b; cases b <;> decide⟩

def succ : Cell → Cell
  | .bit false => .bit true
  | .bit true => .mark
  | .mark => .sep
  | _ => .last

def close : Cell → State
  | .bit false => .item
  | .bit true => .skip (.bit false)
  | .mark => .skip (.bit true)
  | .sep => .skip .mark
  | .last => .skip .sep

def pop := bank (.stay : Cmd Cell) .pop .stay .stay .stay

def decode : Rule Port Cell State
  | .done,_ => (.done,fun _ => .stay)
  | .pair,_ => (.item,pop)
  | .item,v =>
    if v .ctx=some (.bit false) then (.count (.bit false),pop) else (.done,pop)
  | .count c,v =>
    if v .ctx=some (.bit false) then (.count (succ c),pop)
    else (close c,bank .stay .pop (.push c) .stay .stay)
  | .skip c,_ => (close c,pop)

theorem decode_stop : Stopped decode .done := fun _ => rfl

theorem skip (c : Cell) (s t out : L) :
    Runs decode (.count (.bit false)) (bank s (tape (glyph c)++t) out [] []) .item
      (bank s t (c::out) [] []) 9 := by
  let go (q : State) (v : Store Port Cell) := Runs.tick decode q v
  have chains (v : Store Port Cell) :=
    let r := step decode (.count (.bit false)) v
    (go (.count (.bit false)) v).trans (go r.1 r.2)
  cases c with
  | bit b =>
    cases b
    · exact (Runs.one rfl (by intro i;cases i <;> rfl)).mono (by decide)
    · refine (Runs.trans (chains _) (Runs.one rfl ?_)).mono (by decide)
      intro i;cases i <;> rfl
  | mark =>
    refine (Runs.trans (chains _) ((go _ _).trans ((go _ _).trans (Runs.one rfl ?_)))).mono (by decide)
    intro i;cases i <;> rfl
  | sep =>
    refine (Runs.trans (chains _) ((go _ _).trans ((go _ _).trans ((go _ _).trans
      ((go _ _).trans (Runs.one rfl ?_)))))).mono (by decide)
    intro i;cases i <;> rfl
  | last =>
    refine (Runs.trans (chains _) ((go _ _).trans ((go _ _).trans ((go _ _).trans
      ((go _ _).trans ((go _ _).trans ((go _ _).trans (Runs.one rfl ?_)))))))).mono (by decide)
    intro i;cases i <;> rfl

@[simp] theorem pair_tape (x y : T) :
    tape (.pair x y) = .bit false :: (tape x ++ tape y) := by
  simp [tape,TreeIO.word,bits]

theorem items (cs s out : L) (h : T) :
    Runs decode .item (bank s (tape (cells cs)++tape h) out [] []) .done
      (place s h (cs.reverse++out)) (10*cs.length+1) := by
  induction cs generalizing out with
  | nil => exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons c cs ih =>
    rw [cells,pair_tape,List.cons_append,List.append_assoc,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons]
    let t := tape (cells cs)++tape h
    have a : Runs decode .item (bank s (.bit false::(tape (glyph c)++t)) out [] [])
        (.count (.bit false)) (bank s (tape (glyph c)++t) out [] []) 1 :=
      Runs.one rfl (by intro i;cases i <;> rfl)
    exact ((a.trans (skip c s t out)).trans (ih (c::out))).mono (by omega)

def emit := (Sweep.identity Port).call decode .pair .done decode_stop

theorem emit_exec (cs s out : L) (h : T) :
    emit.Exec (place s (.pair (cells cs) h) out) (place s h (cs.reverse++out)) (10*cs.length+2) := by
  have a : Runs decode .pair (place s (.pair (cells cs) h) out) .item
      (bank s (tape (cells cs)++tape h) out [] []) 1 := by
    apply Runs.one rfl
    intro i; cases i <;> simp [place,bank,decode,pop,Cmd.act]
  exact (Sweep.identity Port).invoke decode_stop ((a.trans (items cs s out h)).mono (by omega))
    (fun _ => rfl) (fun _ => rfl) (by intro i e;cases e)

end BitTape.Packing.Walk
#print axioms BitTape.Packing.Walk.emit_exec
