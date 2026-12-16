module

public import BitTapeRecord

@[expose] public section

/-! A rejected candidate is discarded before writing the failure flag.
An accepted one remains available at the result head. -/
namespace BitTape.Validate.Exit

inductive PC where
  | reject
  | accept
  | done
  deriving DecidableEq

instance : Fintype PC where
  elems := {.reject,.accept,.done}
  complete q := by cases q <;> simp

def store (x status : List Cell) : Store Bool Cell
  | false => x
  | true => status

def rule : Rule Bool Cell PC
  | .reject, v =>
    match v false with
    | some _ => (.reject, fun i => if i then .stay else .pop)
    | none => (.done, fun i => if i then .push (.bit false) else .stay)
  | .accept, _ => (.done, fun i => if i then .push (.bit true) else .stay)
  | .done, _ => (.done, fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

theorem reject (x : List Cell) : Runs rule .reject (store x []) .done (store [] [.bit false]) (x.length+1) := by
  induction x with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c cs ih =>
    have one : Runs rule .reject (store (c :: cs) []) .reject (store cs []) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [Nat.add_left_comm 1] using one.trans ih

theorem accept (x : List Cell) : Runs rule .accept (store x []) .done (store x [.bit true]) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

end BitTape.Validate.Exit
