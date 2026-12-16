module

public import BitTapePrivateForestNode
public import BitTapeDrawSubcall
public import BitTapeChoice
public import BitTapeDFSLoop

@[expose] public section

/-! Four public tapes suffice for the local traversal. Each round draws
only when the scheduling call has actually supplied a cofactor request. -/
namespace BitTape.Private.Forest
open BitXCode (T num)
open BitYCost (Within Call)
open BitTape.Pair (Port setup)
open BitTape.Compact (bin)
open TreeIO (tape width state)
set_option maxHeartbeats 4300000
set_option maxRecDepth 26000

def scratch : Link Port Port where
  toSlot
    | .x => some .first
    | .second => some .arg
    | _ => none
  fromSlot
    | .first => some .x
    | .arg => some .second
    | _ => none
  forward := by intro i j e; cases i <;> cases e <;> rfl
  backward := by intro i j e; cases i <;> cases e <;> rfl

def flag (_ : View Port Cell) : Port → Cmd Cell
  | .arg => .push (.bit true)
  | _ => .stay

def prepare (skip : Bool) :=
  (Block.copy Port.x .first (by decide)).seq
    ((Order.Control.one flag).seq (scratch.subcall (TreeIO.body (prepareCode skip))))

def routed (old req : T) (act : Bool) := setup (tape old) (bin act.toNat) (tape req) (bin 1)

def quiet := (Order.Control.one (I:=Port) (fun _ _=>.stay)).draw

def runNode (P : Draw.Block Port) :=
  Draw.Block.choose (fun v=> (v .arg).isSome) (scratch.drawSub P) quiet

def complete :=
  (Move.turn Port.first .arg (by decide)).seq ((Block.clear Port.second).seq
    ((Query.block commitCode).seq ((Block.clear Port.x).seq (Block.move Port.first .x (by decide)))))

def step (skip : Bool) (P : Draw.Block Port) := (prepare skip).draw.seq ((runNode P).seq complete.draw)

def prepFee (skip : Bool) (old req : T) (act : Bool) (n : ℕ) :=
  3*width old+7+TreeIO.bill (prepareCode skip) old req act n

theorem prepare_exec {skip act : Bool} {old req : T} {n : ℕ}
    (h : Call (prepareCode skip) old (.pair req (.bit act)) n) :
    (prepare skip).Exec (state old true) (routed old req act) (prepFee skip old req act n) := by
  let s := setup (tape old) [] (tape old) (bin 1)
  let u := setup (tape old) (bin 1) (tape old) (bin 1)
  have c : (Block.copy Port.x .first (by decide)).Exec (state old true) s (3*(tape old).length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl
      (by intro i e; cases i <;> first | rfl | exact (e rfl).elim)
  have f : (Order.Control.one flag).Exec s u 1 :=
    Order.Control.exec _ _ _ (by intro i; cases i <;> rfl)
  have run : (scratch.subcall (TreeIO.body (prepareCode skip))).Exec u (routed old req act)
      (TreeIO.bill (prepareCode skip) old req act n) := by
    apply scratch.subrun (TreeIO.one h)
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i e; cases i <;> first | rfl | cases e
  refine (c.seq (f.seq run)).mono ?_
  simp only [prepFee,TreeIO.tape_len]
  omega

theorem runNode_yes {P : Draw.Block Port} {old req reply : T} {bits : List Bool} {n : ℕ}
    (h : P.Exec (state req true) (state reply false) bits n) :
    (runNode P).Exec (routed old req true) (routed old reply false) bits (n+3) := by
  have nstep : (scratch.drawSub P).Exec (routed old req true) (routed old reply false) bits n :=
    scratch.drawRun h (by intro i; cases i <;> rfl)
      (by intro i; cases i <;> rfl) (by intro i e; cases i <;> first | rfl | cases e)
  exact (Draw.Block.choose_yes (cond:=fun v=> (v Port.arg).isSome) (D:=quiet) rfl nstep).mono (by omega)

theorem runNode_no (P : Draw.Block Port) (old req : T) :
    (runNode P).Exec (routed old req false) (routed old req false) [] 4 := by
  have nstep : quiet.Exec (routed old req false) (routed old req false) [] 1 :=
    (Order.Control.exec (fun _ _=>.stay) _ _ (fun _=>rfl)).draw
  exact (Draw.Block.choose_no (cond:=fun v=> (v Port.arg).isSome) (P:=scratch.drawSub P) rfl nstep).mono (by decide)

def commitPrice (old reply new : T) (act : Bool) (n : ℕ) :=
  width reply+width old+4*width new+20+Query.fee commitCode old reply new act n

theorem complete_exec {old reply new : T} {act : Bool} {n : ℕ}
    (proof : Call commitCode (.pair reply old) (.pair new (.bit act)) n) :
    complete.Exec (routed old reply false) (state new act) (commitPrice old reply new act n) := by
  let s := setup (tape old) (tape reply).reverse [] (bin 1)
  let u := setup [] [] (tape new) (bin act.toNat)
  have a : (Move.turn Port.first .arg (by decide)).Exec (routed old reply false) s ((tape reply).length+1) :=
    Move.turn_exec _ _ (by decide) (z:=[]) rfl rfl rfl (by simp only [List.append_nil]; rfl) (by
      intro i e f; cases i <;> first | rfl | exact (e rfl).elim | exact (f rfl).elim)
  have b : (Block.clear Port.second).Exec s (Query.input old reply) 3 :=
    Block.clear_exec _ (a:=bin 1) rfl rfl (by intro i e; cases i <;> first | rfl | exact (e rfl).elim)
  have c := Query.exec proof
  have d : (Block.clear Port.x).Exec (Query.output old new act) u ((tape old).length+2) :=
    Block.clear_exec _ rfl rfl (by intro i e; cases i <;> first | rfl | exact (e rfl).elim)
  have t : (Block.move Port.first .x (by decide)).Exec u (state new act) (4*(tape new).length+7) :=
    Block.move_exec _ _ (by decide) rfl rfl rfl rfl (by
      intro i e f; cases i <;> first | rfl | exact (e rfl).elim | exact (f rfl).elim)
  refine (a.seq (b.seq (c.seq (d.seq t)))).mono ?_
  simp only [TreeIO.tape_len,commitPrice]
  omega

def roundFee (skip : Bool) (old req reply new : T) (ask active : Bool) (u v n : ℕ) :=
  prepFee skip old req ask u+commitPrice old reply new active v+n+6

theorem go {P : Draw.Block Port} {skip active : Bool} {old req reply new : T} {coins : List Bool} {u v n : ℕ}
    (openQ : Call (prepareCode skip) old (.pair req (.bit true)) u)
    (draw : P.Exec (state req true) (state reply false) coins n)
    (closeQ : Call commitCode (.pair reply old) (.pair new (.bit active)) v) :
    (step skip P).Exec (state old true) (state new active) coins (roundFee skip old req reply new true active u v n) := by
  have h := (prepare_exec openQ).draw.seq ((runNode_yes (old:=old) draw).seq (complete_exec closeQ).draw)
  rw [List.append_nil,List.nil_append] at h
  exact h.mono (by unfold roundFee; omega)

theorem idle (P : Draw.Block Port) {skip active : Bool} {old req new : T} {u v : ℕ}
    (openQ : Call (prepareCode skip) old (.pair req (.bit false)) u)
    (closeQ : Call commitCode (.pair req old) (.pair new (.bit active)) v) :
    (step skip P).Exec (state old true) (state new active) [] (roundFee skip old req req new false active u v 1) := by
  have h := (prepare_exec openQ).draw.seq ((runNode_no P old req).seq (complete_exec closeQ).draw)
  exact h.mono (by unfold roundFee; omega)

end BitTape.Private.Forest
