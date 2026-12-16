module

public import BitTapeOrderWord

@[expose] public section

/-! A common streaming loop for adding two words and scaling a word.
Paired addition stops at the first exhausted input, and restores the
reversed result directly in front of the unvisited right tail. Scaling
saves the right operand simultaneously with loading its coefficients. -/
namespace BitTape.Order.Stream
open LiteralPublicOrder BitPublicOrderClock
open BitTape.Order.Add (term Port)


inductive Stack where
  | a | b | x | y | z | s | u | go
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.a,.b,.x,.y,.z,.s,.u,.go}
  complete i := by cases i <;> simp

def st (a b x y z s u g : L) : Store Stack Cell
  | .a => a
  | .b => b
  | .x => x
  | .y => y
  | .z => z
  | .s => s
  | .u => u
  | .go => g

def first : Link Add.Port Stack where
  toSlot
    | .x => some .a
    | .y => some .x
    | .out => none
  fromSlot
    | .a => some .x
    | .x => some .y
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def second : Link Add.Port Stack where
  toSlot
    | .x => some .b
    | .y => some .y
    | .out => some .s
  fromSlot
    | .b => some .x
    | .y => some .y
    | .s => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def coeff : Link Add.Port Stack where
  toSlot
    | .x => some .x
    | .y => some .y
    | .out => some .z
  fromSlot
    | .x => some .x
    | .y => some .y
    | .z => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def close : Link Add.Port Stack where
  toSlot
    | .x => some .z
    | .y => some .u
    | .out => none
  fromSlot
    | .z => some .x
    | .u => some .y
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def pour : Link Add.Port Stack where
  toSlot
    | .x => some .a
    | .y => some .u
    | .out => none
  fromSlot
    | .a => some .x
    | .u => some .y
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def unwind : Link Add.Port Stack where
  toSlot
    | .x => some .u
    | .y => some .b
    | .out => none
  fromSlot
    | .u => some .x
    | .b => some .y
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def restore : Link Add.Port Stack where
  toSlot
    | .x => some .s
    | .y => some .b
    | .out => none
  fromSlot
    | .s => some .x
    | .b => some .y
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def product : Link Add.Port Stack where
  toSlot
    | .x => some .u
    | .y => some .a
    | .out => none
  fromSlot
    | .u => some .x
    | .a => some .y
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def alive (a b : L) : L := if a.head?.isSome && b.head?.isSome then [.mark] else []

def guardRule (repeatTest : Bool) : Rule Stack Cell Bool
  | false,v =>
    (true, fun i => match i with
      | .go => if (v .a).isSome && (v .b).isSome then
          if repeatTest then .stay else .push .mark
        else .pop
      | _ => .stay)
  | true,_ => (true,fun _ => .stay)

def guard (r : Bool) := (Sweep.identity Stack).call (guardRule r) false true (fun _ => rfl)

theorem guard_exec (r : Bool) (a b u : L) :
    (guard r).Exec (st a b [] [] [] [] u (if r then [.mark] else []))
      (st a b [] [] [] [] u (alive a b)) 1 := by
  have h : Runs (guardRule r) false (st a b [] [] [] [] u (if r then [.mark] else []))
      true (st a b [] [] [] [] u (alive a b)) 1 := by
    apply Runs.one rfl
    intro i
    cases i <;> try rfl
    cases a <;> cases b <;> cases r <;> rfl
  exact (Sweep.identity Stack).invoke (fun _ => rfl) h
    (fun _ => rfl) (fun _ => rfl) (by intro i e; cases e)

def pair (P : Block Port) (save : Bool) : Block Stack :=
  ((second.subcall (Shift.action (.read save))).seq (coeff.subcall P)).seq
    ((Block.clear .y).seq (close.subcall (Shift.action (.turn true))))

theorem pair_exec {P : Block Port} {x y z : ℤ} {n : ℕ}
    (h : P.Exec (Add.bank (term x) (term y) []) (Add.bank (term x) (term y) (term z)) n)
    (save : Bool) (a b s u g : L) :
    (pair P save).Exec (st a (record y++b) (term x) [] [] s u g)
      (st a b (term x) [] [] (Shift.saving save (record y) s) ((record z).reverse++u) g)
      (n+3*width y+width z+8) := by
  let r := Shift.saving save (record y) s
  let a1 := st a b (term x) (term y) [] r u g
  let a2 := st a b (term x) (term y) (term z) r u g
  let a3 := st a b (term x) [] (term z) r u g
  have run := Shift.read_exec save y b s
  unfold pair
  have rd := second.subrun (m:=st a (record y++b) (term x) [] [] s u g) (s:=a1) run
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have op := coeff.subrun (m:=a1) (s:=a2) h
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have cl := Block.clear_exec (m:=a2) (s:=a3) .y (a:=term y) rfl rfl
    (by intro i e; cases i <;> first | rfl | contradiction)
  have wr := close.subrun (m:=a3) (s:=st a b (term x) [] [] r ((record z).reverse++u) g)
    (Shift.close_exec z u [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have l : (term y).length = width y := Add.term_length _
  exact ((rd.seq op).seq (cl.seq wr)).mono (by omega)

def addPair (P : Block Port) :=
  (((first.subcall (Shift.action (.read false))).seq (pair P false)).seq
    (Block.clear .x)).seq (guard true)

def waiting (a b u : L) := st a b [] [] [] [] u (alive a b)

theorem addPair_exec {P : Block Port} {x y z : ℤ} {n : ℕ}
    (h : P.Exec (Add.bank (term x) (term y) []) (Add.bank (term x) (term y) (term z)) n)
    (a b u : L) :
    (addPair P).Exec (waiting (record x++a) (record y++b) u)
      (waiting a b ((record z).reverse++u))
      (n+3*width x+3*width y+width z+16) := by
  let t := (record z).reverse++u
  let a1 := st a (record y++b) (term x) [] [] [] u [.mark]
  let a2 := st a b (term x) [] [] [] t [.mark]
  let a3 := st a b [] [] [] [] t [.mark]
  have rd := first.subrun (m:=waiting (record x++a) (record y++b) u) (s:=a1)
    (Shift.read_exec false x a [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have op := pair_exec h false a b [] u [.mark]
  have cl := Block.clear_exec (m:=a2) (s:=a3) .x (a:=term x) rfl rfl
    (by intro i e; cases i <;> first | rfl | contradiction)
  have l : (term x).length = width x := Add.term_length _
  exact (((rd.seq op).seq cl).seq (guard_exec true a b t)).mono (by omega)

end BitTape.Order.Stream
#print axioms BitTape.Order.Stream.addPair_exec
