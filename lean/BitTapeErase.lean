module

public import BitTapeRecord

@[expose] public section

/-! Two local clear loops. Blank cells cost one test at each exit. -/
namespace BitTape.Erase
def store (x y : List Cell) : Store Bool Cell
  | false => x
  | true => y

inductive PC where
  | left | right | done
  deriving DecidableEq

instance : Fintype PC := ⟨{.left,.right,.done},by intro i; cases i <;> simp⟩

def rule : Rule Bool Cell PC
  | .left,h =>
    match h false with
    | none => (.right,fun _ => .stay)
    | some _ => (.left, fun i => if i then .stay else .pop)
  | .right,h =>
    match h true with
    | none => (.done,fun _ => .stay)
    | some _ => (.right,fun i => if i then .pop else .stay)
  | .done,_ => (.done,fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

theorem left (x y : List Cell) :
    Runs rule .left (store x y) .right (store [] y) (x.length+1) := by
  induction x with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c x ih =>
    have a : Runs rule .left (store (c::x) y) .left (store x y) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [Nat.one_add,List.length_cons] using a.trans ih

theorem right (y : List Cell) :
    Runs rule .right (store [] y) .done (store [] []) (y.length+1) := by
  induction y with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c y ih =>
    have a : Runs rule .right (store [] (c::y)) .right (store [] y) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [Nat.one_add,List.length_cons] using a.trans ih

theorem run (x y : List Cell) :
    Runs rule .left (store x y) .done (store [] []) (x.length+y.length+2) :=
  ((left x y).trans (right y)).mono (by omega)

end BitTape.Erase
#print axioms BitTape.Erase.run
