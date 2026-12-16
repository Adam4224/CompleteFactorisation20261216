module

public import BitTapeGenusWord
public import BitTapeDrawBlock
public import BitTapeSweep

@[expose] public section

namespace BitTape.Offer
open BitXCode (T)
open BitTape.Pair (Port setup)
open TreeIO (tape)
inductive PC where
  | start | high | low | zero | one | node | top | done
  deriving DecidableEq
instance : Fintype PC :=
  ⟨{.start,.high,.low,.zero,.one,.node,.top,.done},by intro i;cases i <;> simp⟩

def push (q : PC) (x : Bool) := Draw.pureStep (I:=Port) (Γ:=Cell) q
  (fun | .x => .push (.bit x) | _ => .stay)

def rule : Draw.Rule Port Cell PC
  | .start,_ => (true,fun b => (if b then .high else .one,
    fun | .x => .pop | .arg => .push (.bit b) | _ => .stay))
  | .high,_ => push .low true
  | .low,_ => push .zero true
  | .zero,_ => push .node false
  | .one,_ => push .node true
  | .node,_ => push .top false
  | .top,_ => push .done false
  | .done,_ => Draw.idle .done

def work (x : List Cell) (w : List Bool) := setup x (bits w) [] (Compact.bin 1)
abbrev Run := Draw.Runs rule

def block := (Sweep.identity Port).drawCall rule .start .done (fun _ => rfl)
theorem give (b : Bool) (x : List Cell) (w : List Bool) :
    Run .start (work (.bit false::x) w) .done
      (work (bits (false::false::TreeIO.word (.bit b))++x) (b::w)) [b] 6 := by
  have a : Run .start (work (.bit false::x) w) (if b then .high else .one)
      (work x (b::w)) [b] 1 := .one b rfl rfl (by intro i;cases i <;> rfl)
  have stop (x : List Cell) (w : List Bool) :
      Run .node (work x w) .done (work (.bit false::.bit false::x) w) [] 2 := by
    have j : Run .node (work x w) .top (work (.bit false::x) w) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    have q : Run .top (work (.bit false::x) w) .done (work (.bit false::.bit false::x) w) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    exact j.trans q
  cases b
  · have r : Run .one (work x (false::w)) .node (work (.bit true::x) (false::w)) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    exact ((a.trans r).trans (stop _ _)).mono (by decide)
  · let y := true::w
    have p : Run .high (work x y) .low (work (.bit true::x) y) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    have q : Run .low (work (.bit true::x) y) .zero (work (.bit true::.bit true::x) y) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    have s : Run .zero (work (.bit true::.bit true::x) y) .node
        (work (.bit false::.bit true::.bit true::x) y) [] 1 :=
      .one false rfl rfl (by intro i;cases i <;> rfl)
    exact (((a.trans p).trans q).trans s).trans (stop _ _)

theorem exec (h : T) (w : List Bool) (b : Bool) :
    block.Exec (work (tape (.pair (.bits w) h)) w)
      (work (tape (.pair (.bits (b::w)) h)) (b::w)) [b] 6 := by
  let t := TreeIO.word (.bits w) ++ TreeIO.word h
  have eq : tape (.pair (.bits (b::w)) h) = bits (false::false::TreeIO.word (.bit b)) ++ bits t := by
    change tape (.pair (.pair (.bit b) (.bits w)) h) = _
    simp [tape,TreeIO.word,bits,t]
  rw [eq]
  apply (Sweep.identity Port).drawInvoke (fun _ => rfl) (give b (bits t) w)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i e; cases e
end BitTape.Offer
#print axioms BitTape.Offer.exec
