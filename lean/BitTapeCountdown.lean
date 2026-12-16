module

public import BitTapeCountdownMath

@[expose] public section

/-! One controller for decrement and inverse increment. Tape false
contains a canonical little-endian word. Tape true saves a mark for
each traversed low digit. The high 1 is removed on crossing a power
of two and reconstructed on the inverse transition. -/
namespace BitTape.Countdown
open BitXHeap (Word)
inductive PC where
  | scan (up : Bool) | pivot (up : Bool) | fill (up : Bool) | done
  deriving DecidableEq
instance : Fintype PC :=
  ⟨{.scan false,.scan true,.pivot false,.pivot true,.fill false,.fill true,.done},
    by intro i;cases i <;> simp⟩

def idle : Bool → Cmd Cell := fun _ => .stay
def rule : Rule Bool Cell PC
  | .scan up,v =>
    match v false with
    | some (.bit b) => if b=up then
        (.scan up,fun s => if s then .push .mark else .pop)
      else (.pivot up,fun s => if s then .stay else .pop)
    | _ => (.pivot up,idle)
  | .pivot up,v =>
    (.fill up,fun s => if s then .stay else
      if up || (v false).isSome then .push (.bit up) else .stay)
  | .fill up,v =>
    match v true with
    | none => (.done,idle)
    | some _ => (.fill up,fun s => if s then .pop else .push (.bit (!up)))
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _ => rfl

def st (x : Word) (m : ℕ) : Store Bool Cell :=
  fun b => if b then List.replicate m .mark else bits x
def store (n : ℕ) := st (code n) 0

abbrev Run := Runs rule
def side (up : Bool) (x y : Word) := if up then y else x

theorem fill (up : Bool) (y : Word) (m : ℕ) :
    Run (.fill up) (st y m) .done (st (List.replicate m (!up) ++ y) 0) (m+1) := by
  induction m generalizing y with
  | zero => exact .one rfl (by intro i;cases i <;> rfl)
  | succ m ih =>
    have h : Run (.fill up) (st y (m+1)) (.fill up) (st ((!up)::y) m) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    rw [List.replicate_add,List.append_assoc]
    exact (h.trans (ih ((!up)::y))).mono (by omega)

theorem sweep (up : Bool) {x y : Word} (h : Step x y) (m : ℕ) :
    Run (.scan up) (st (side up x y) m) .done
      (st (List.replicate m (!up) ++ side up y x) 0)
      (2*borrow x + m + 3) := by
  induction h generalizing m with
  | last =>
    have a : Run (.scan up) (st (side up [true] []) m) (.pivot up) (st [] m) 1 :=
      .one (by cases up <;> rfl) (by intro i;cases up <;> cases i <;> rfl)
    have b : Run (.pivot up) (st [] m) (.fill up) (st (side up [] [true]) m) 1 :=
      .one rfl (by intro i;cases up <;> cases i <;> rfl)
    exact ((a.trans b).trans (fill up _ m)).mono (by simp [borrow];omega)
  | odd b bs =>
    have a : Run (.scan up) (st (side up (true::b::bs) (false::b::bs)) m)
        (.pivot up) (st (b::bs) m) 1 :=
      .one (by cases up <;> rfl) (by intro i;cases up <;> cases i <;> rfl)
    have c : Run (.pivot up) (st (b::bs) m)
        (.fill up) (st (side up (false::b::bs) (true::b::bs)) m) 1 :=
      .one rfl (by intro i;cases up <;> cases i <;> rfl)
    exact ((a.trans c).trans (fill up _ m)).mono (by simp [borrow];omega)
  | @borrow x y h ih =>
    have a : Run (.scan up) (st (side up (false::x) (true::y)) m)
        (.scan up) (st (side up x y) (m+1)) 1 :=
      .one (by cases up <;> rfl) (by intro i;cases up <;> cases i <;> rfl)
    have b := a.trans (ih (m+1))
    rw [List.replicate_add,List.append_assoc,
      show List.replicate 1 (!up) ++ side up y x=side up (true::y) (false::x) by cases up <;> rfl] at b
    exact b.mono (by simp [borrow];omega)

theorem down (n : ℕ) : Run (.scan false) (store (n+1)) .done (store n)
    (2*borrow (code (n+1))+3) := sweep false (step n) 0

theorem up (n : ℕ) : Run (.scan true) (store n) .done (store (n+1))
    (2*borrow (code (n+1))+3) := sweep true (step n) 0

end BitTape.Countdown
#print axioms BitTape.Countdown.down
#print axioms BitTape.Countdown.up
