module

public import BitTapeFairStop
public import BitTapeRecord

@[expose] public section

/-! Journal for an interruptible physical machine. The two log columns
per tape encode one inverse movement, including the prior cell for a
write. The budget counts physical transitions of the inner machine. -/
namespace BitTape.Watch
open Turing
variable {I : Type}
abbrev Move := Motion Cell
abbrev T := Tape (Option Cell)
abbrev Moves (I : Type) := I → Move
abbrev Log (I : Type) := List (Moves I)
abbrev Aux (I : Type) := Bool ⊕ I ⊕ I
abbrev Stack (I : Type) := I ⊕ Aux I

def undo (d : Move) (old : Option Cell) : Move :=
  match d with
  | .stay => .stay
  | .left => .right
  | .right => .left
  | .write _ => .write old

theorem undo_act (d : Move) (x : T) : (undo d x.head).act (d.act x) = x := by
  cases d with
  | stay => rfl
  | left => exact Tape.move_left_right _
  | right => exact Tape.move_right_left _
  | write c => exact Tape.write_self x

def kind : Move → Cell
  | .stay => .mark
  | .left => .bit false
  | .right => .bit true
  | .write none => .sep
  | .write (some _) => .last

def payload : Move → Cell
  | .write (some x) => x
  | _ => .mark

def decode : Option Cell → Option Cell → Move
  | some (.bit false),_ => .left
  | some (.bit true),_ => .right
  | some .last,c => .write c
  | some .sep,_ => .write none
  | _,_ => .stay

theorem roundtrip (d : Move) : decode (some (kind d)) (some (payload d))=d := by
  cases d with
  | write o => cases o <;> rfl
  | _ => rfl

def actions (d : Moves I) (m : Surface I Cell) : Surface I Cell :=
  fun i => (d i).act (m i)

def inverse (d : Moves I) (v : View I Cell) : Moves I := fun i => undo (d i) (v i)

theorem cancel (d : Moves I) (m : Surface I Cell) :
    actions (inverse d (heads m)) (actions d m)=m :=
  funext fun i => undo_act (d i) (m i)

def book (n : ℕ) (l : Log I) : Store (Aux I) Cell
  | .inl false => List.replicate n .mark
  | .inl true => List.replicate l.length .mark
  | .inr (.inl i) => l.map fun d => kind (d i)
  | .inr (.inr i) => l.map fun d => payload (d i)

def grow (d : Moves I) : Aux I → Cmd Cell
  | .inl false => .pop
  | .inl true => .push .mark
  | .inr (.inl i) => .push (kind (d i))
  | .inr (.inr i) => .push (payload (d i))

def shrink : Aux I → Cmd Cell
  | .inl false => .push .mark
  | _ => .pop

theorem grow_book (n : ℕ) (l : Log I) (d : Moves I) :
    update (grow d) (book (n+1) l) = book n (d::l) := by
  funext i
  rcases i with (_|_)|i|i <;> rfl

theorem shrink_book (n : ℕ) (l : Log I) (d : Moves I) :
    update shrink (book n (d::l)) = book (n+1) l := by
  funext i
  rcases i with (_|_)|i|i <;> rfl

def combine {α : Type} (m : I → α) (b : Aux I → α) : Stack I → α := Sum.elim m b
def surface (m : Surface I Cell) (n : ℕ) (l : Log I) := combine m (mount (book n l))
def main (v : View (Stack I) Cell) : View I Cell := fun i => v (.inl i)
def read (v : View (Stack I) Cell) : Moves I := fun i =>
  decode (v (.inr (.inr (.inl i)))) (v (.inr (.inr (.inr i))))

theorem read_log (m : Surface I Cell) (n : ℕ) (l : Log I) (d : Moves I) :
    read (heads (surface m n (d::l))) = d := funext fun i => roundtrip (d i)

def initial (m : Store I Cell) (n : ℕ) := combine m (book n [])

theorem initial_mount (m : Store I Cell) (n : ℕ) :
    mount (initial m n) = surface (mount m) n [] := by
  funext i; cases i <;> rfl

end BitTape.Watch
#print axioms BitTape.Watch.cancel
#print axioms BitTape.Watch.read_log
