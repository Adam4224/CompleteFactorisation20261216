module

public import BitTapeScaleMathModulus
public import BitTapePorts
public import BitTapeChain

@[expose] public section

/-! The literal field word and the scalar source retain separate ports.
A temporary copy of the modulus is erased after use. -/
namespace BitTape.MaskPrepare
open SparseBitField (seedWord)
open SparseSolverField (Seed)
open BitTape.Column (modulus L)

abbrev Stack := Option Column.Stack

def view (x f m z : L) : Store Stack Cell
  | none => f
  | some i => Column.setup x m z i

def setup (x f z : L) := view x f [] z

def loadWires : Ports FieldWord.Stack Stack where
  slot
    | .src => none
    | .mod => some .mod
    | .save => some .modRev
  owner
    | none => some .src
    | some .mod => some .mod
    | some .modRev => some .save
    | _ => none
  own i := by cases i <;> rfl
  unique j i h := by
    cases j with
    | none => cases i <;> first | rfl | contradiction
    | some j => cases j <;> cases i <;> first | rfl | contradiction

def maskWires : Ports Column.Stack Stack where
  slot := some
  owner := id
  own _ := rfl
  unique _ _ h := h.symm

theorem load_put (x f m : L) :
    loadWires.put (setup x f []) (FieldWord.bank f m []) = view x f m [] := by
  funext i
  cases i with
  | none => rfl
  | some i => cases i <;> rfl

theorem mask_put (x f m z : L) :
    maskWires.put (setup x f []) (Column.setup x m z) = view x f m z := by
  funext i; cases i <;> rfl

def load := loadWires.wire FieldWord.rule

theorem load_run {k : ℕ} (field : Seed k) (x : L) :
    let f := seedWord field
    Runs load (.copy none) (setup x (FieldWord.literal f) []) .done
      (view x (FieldWord.literal f) (modulus k f) []) (FieldWord.cost k) := by
  have h := (FieldWord.run field).wire loadWires (setup x (FieldWord.literal (seedWord field)) [])
  rw [load_put,load_put] at h
  exact h

def clear : Rule Stack Cell Bool
  | true,_ => (true, fun _=>.stay)
  | false,h =>
    match h (some .mod) with
    | none => (true, fun _=>.stay)
    | some _ => (false, fun
      | some .mod => .pop
      | _ => .stay)

theorem clear_stopped : Stopped clear true := fun _=>rfl

theorem clear_run (x f m z : L) :
    Runs clear false (view x f m z) true (setup x f z) (m.length+1) := by
  induction m with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c m ih =>
    have t : Runs clear false (view x f (c::m) z) false (view x f m z) 1 := by
      apply Runs.one rfl
      intro i
      cases i with
      | none => rfl
      | some i => cases i <;> rfl
    exact (t.trans ih).mono (by simp;omega)

end BitTape.MaskPrepare
#print axioms BitTape.MaskPrepare.load_run
#print axioms BitTape.MaskPrepare.clear_run
