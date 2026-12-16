module

public import BitTapeRecord

@[expose] public section

/-! Right-to-left reduction of adjacent equal keys. First reverse the
record order, preserving the order of symbols inside each record.
The same four stacks suffice for the fold. -/
namespace BitTape.Reduce
set_option maxRecDepth 8000

inductive Stack where
  | main | back | temp | save
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.main,.back,.temp,.save},by intro i; cases i <;> simp⟩

inductive PC where
  | start | flip | fold | cmp (same : Bool) | more | add | clear | restore | emit | done
  deriving Fintype, DecidableEq

abbrev L := List Cell

def bank {α : Type} (x y t s : α) : Stack → α
  | .main => x
  | .back => y
  | .temp => t
  | .save => s

def setup (x : L) : Store Stack Cell := bank x [] [] []
def idle : Stack → Cmd Cell := fun _ => .stay
def both (x y : Cell) : Stack → Cmd Cell := bank .pop .pop (.push y) (.push x)

def rule : Rule Stack Cell PC
  | .start,h =>
    match h .main with
    | none => (.fold,idle)
    | some c =>
      (if c = .last then .flip else .start,bank .pop .stay (.push c) .stay)
  | .flip,h =>
    match h .temp with
    | none => (.start,idle)
    | some c => (.flip,bank .stay (.push c) .pop .stay)
  | .fold,h =>
    match h .back,h .main with
    | none,_ => (.done,idle)
    | some .mark, some .mark => (.cmp true,both .mark .mark)
    | _,_ => (.more,idle)
  | .cmp same,h =>
    match h .main,h .back with
    | some (.bit x), some (.bit y) =>
      (.cmp (same && (x == y)),both (.bit x) (.bit y))
    | some .sep, some .sep =>
      (if same then .add else .more,both .sep .sep)
    | _,_ => (.done,idle)
  | .more,h =>
    match h .back with
    | none => (.done,idle)
    | some c => (if c = .last then .restore else .more,bank .stay .pop (.push c) .stay)
  | .add,h =>
    match h .main,h .back with
    | some (.bit x), some (.bit y) => (.add,bank .pop .pop (.push (.bit (y ^^ x))) .stay)
    | some .last, some .last => (.clear,bank .stay .pop .stay .stay)
    | _,_ => (.done,idle)
  | .clear,h =>
    match h .save with
    | some _ => (.clear,bank .stay .stay .stay .pop)
    | none => (.emit,idle)
  | .restore,h =>
    match h .save with
    | some c => (.restore,bank (.push c) .stay .stay .pop)
    | none => (.emit,idle)
  | .emit,h =>
    match h .temp with
    | some c => (.emit,bank (.push c) .stay .pop .stay)
    | none => (.fold,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _ => rfl

abbrev Run := Runs rule

def recBody (w : ℕ) (x : Row) : L :=
  .mark :: (bits (high x.1 w) ++ .sep :: bits x.2)

def row (w : ℕ) (x : Row) : L := recBody w x ++ [.last]

theorem stage_eq (w : ℕ) (x : Row) : stage w 0 x = row w x := by
  simp [stage,digits,pack,row,recBody,bits]

theorem output_eq (w : ℕ) (xs : List Row) : output w xs = xs.flatMap (row w) := by
  rw [output,block,funext (stage_eq w)]

@[simp] theorem rec_size (w : ℕ) (x : Row) :
    (recBody w x).length = w+x.2.length+2 := by
  simp [recBody,bits,high,low]
  omega

@[simp] theorem row_size (w : ℕ) (x : Row) :
    (row w x).length = w+x.2.length+3 := by simp [row]

theorem no_last (w : ℕ) (x : Row) : Cell.last ∉ recBody w x := by
  simp [recBody,bits]

end BitTape.Reduce
