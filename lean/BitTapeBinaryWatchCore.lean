module

public import BitTapeCountdown
public import BitTapeWatchExact

@[expose] public section

/-! A binary budget instead of a pre-expanded unary tape. The old
unary budget port stays blank. A saved word occupies exactly n.size
cells, and no initial pass over them is necessary. -/
namespace BitTape.BinaryWatch
open Watch (Log Moves Move)
variable {I Q : Type}

abbrev Stack (I : Type) := Watch.Stack I ⊕ Bool
abbrev PC (I Q : Type) := Watch.PC I Q ⊕ Q × Bool × Control Bool Cell Countdown.PC
abbrev Outer (I Q : Type) := State (Stack I) Cell (PC I Q)

def grow (d : Moves I) : Watch.Aux I → Cmd Cell
  | .inl false => .stay
  | j => Watch.grow d j

def shrink : Watch.Aux I → Cmd Cell
  | .inl false => .stay
  | j => Watch.shrink j

theorem grow_book (l : Log I) (d : Moves I) :
    update (grow d) (Watch.book 0 l) = Watch.book 0 (d::l) := by
  funext i
  rcases i with (_|_)|i|i <;> rfl

theorem shrink_book (l : Log I) (d : Moves I) :
    update shrink (Watch.book 0 (d::l)) = Watch.book 0 l := by
  funext i
  rcases i with (_|_)|i|i <;> rfl

def frame (t : Surface (Watch.Stack I) Cell) (n : ℕ) : Surface (Stack I) Cell :=
  Sum.elim t (mount (Countdown.store n))

def initial (m : Store I Cell) (n : ℕ) : Store (Stack I) Cell :=
  Sum.elim (Watch.initial m 0) (Countdown.store n)

theorem initial_mount (m : Store I Cell) (n : ℕ) :
    mount (initial m n) = frame (Watch.surface (mount m) 0 []) n := by
  funext i
  rcases i with i|i
  · exact congrFun (Watch.initial_mount m 0) i
  · rfl

def lift (n : ℕ) (x : Watch.Outer I Q) : Outer I Q :=
  ⟨.inl x.control,frame x.tapes n,x.cursor⟩
def active (x : Watch.Inner I Q) (n : ℕ) (l : Log I) := lift n (Watch.active x 0 l)
def clearing (x : Watch.Inner I Q) (n : ℕ) (l : Log I) := lift n (Watch.clearing x 0 l)
def start (x : Watch.Inner I Q) (n : ℕ) := active x n []
def finish (x : Watch.Inner I Q) (n : ℕ) := lift n (Watch.finish x 0)

def countState (q : Q) (up : Bool) (main : Surface (Watch.Stack I) Cell)
    (pc : Countdown.PC) (m : Store Bool Cell) (p : ℕ) : Outer I Q :=
  ⟨.inr (q,up,.inl pc),Sum.elim main (mount m),p⟩

def counting (x : Watch.Inner I Q) (n : ℕ) (l : Log I) (up : Bool) : Outer I Q :=
  countState x.control up (Watch.surface x.tapes 0 l) (.scan up) (Countdown.store n) x.cursor

def inner (v : View (Stack I) Cell) : View (Watch.Stack I) Cell := fun i => v (.inl i)
def main (v : View (Stack I) Cell) : View I Cell := Watch.main (inner v)
def small (v : View (Stack I) Cell) : View Bool Cell := fun i => v (.inr i)
def budget (v : View (Stack I) Cell) := (small v false).isSome

theorem budget_pos (m : Surface (Watch.Stack I) Cell) (n : ℕ) :
    budget (heads (frame m (n+1)))=true := by
  change ((load (bits (Countdown.code (n+1)))).head).isSome=true
  rw [Countdown.code_pos (Nat.zero_lt_succ n)]
  rfl

def core (d : Moves (Watch.Stack I)) : Moves (Stack I) := Sum.elim d Watch.stay
def countMove (d : Moves Bool) : Moves (Stack I) := Sum.elim Watch.stay d

theorem core_act (d : Moves (Watch.Stack I)) (m : Surface (Watch.Stack I) Cell) (n : ℕ) :
    Watch.actions (core d) (frame m n) = frame (Watch.actions d m) n := by
  funext i;cases i <;> rfl

theorem finite [Fintype I] [Fintype Q] :
    Finite (Stack I) ∧ Finite (PC I Q) ∧ Finite (View (Stack I) Cell) := by
  classical
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end BitTape.BinaryWatch
#print axioms BitTape.BinaryWatch.finite
