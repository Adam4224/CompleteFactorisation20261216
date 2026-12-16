module

public import BitTapeReplayRule

@[expose] public section

/-! Initialize the accumulator from the layout of the vector,
then at the end replace the vector with the accumulated result.
The same four tapes serve both tasks. -/
namespace BitTape.Replay
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 1024
namespace Frame


inductive Stack where
  | x | z | a | b
  deriving DecidableEq, Repr

instance : Fintype Stack := ⟨{.x,.z,.a,.b},by intro i; cases i <;> simp⟩

def bank {α : Type} (x z a b : α) : Stack → α
  | .x => x
  | .z => z
  | .a => a
  | .b => b

def setup (x z : L) : Store Stack Cell := bank x z [] []

inductive PC where
  | header | payload | rewind | wipe | send | done
  deriving DecidableEq, Repr

instance : Fintype PC :=
  ⟨{.header,.payload,.rewind,.wipe,.send,.done},by intro i; cases i <;> simp⟩

def idle : Stack → Cmd Cell := fun _=>.stay
def copy (c : Cell) : Stack → Cmd Cell := bank .pop .stay (.push c) (.push c)

def rule : Rule Stack Cell PC
  | .header,h =>
    match h .x with
    | some .sep => (.payload,copy .sep)
    | some c => (.header,copy c)
    | none => (.rewind,idle)
  | .payload,h =>
    match h .x with
    | some .last => (.header,copy .last)
    | some c => (.payload,bank .pop .stay (.push c) (.push (.bit false)))
    | none => (.done,idle)
  | .rewind,h =>
    match h .a,h .b with
    | some a,some b => (.rewind,bank (.push a) (.push b) .pop .pop)
    | _,_ => (.done,idle)
  | .wipe,h =>
    match h .z with
    | some z => (.wipe,bank .pop .pop (.push z) .stay)
    | none => (.send,idle)
  | .send,h =>
    match h .a with
    | some a => (.send,bank (.push a) .stay .pop .stay)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl

theorem rewind {a b : L} (len : a.length=b.length) (x z : L) :
    Runs rule .rewind (bank x z a b) .done (setup (a.reverse++x) (b.reverse++z))
      (a.length+1) := by
  induction a generalizing b x z with
  | nil =>
    cases b with
    | nil => exact .one rfl (by intro i; cases i <;> rfl)
    | cons => simp at len
  | cons c a ih =>
    cases b with
    | nil => simp at len
    | cons d b =>
      have h := ih (Nat.succ.inj len) (c::x) (d::z)
      simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
      exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem wipe {x z : L} (len : x.length=z.length) (a : L) :
    Runs rule .wipe (bank x z a []) .send (bank [] [] (z.reverse++a) []) (x.length+1) := by
  induction x generalizing z a with
  | nil =>
    cases z with
    | nil => exact .one rfl (by intro i; cases i <;> rfl)
    | cons => simp at len
  | cons c x ih =>
    cases z with
    | nil => simp at len
    | cons d z =>
      have h := ih (Nat.succ.inj len) (d::a)
      simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
      exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem send (x a : L) :
    Runs rule .send (bank x [] a []) .done (setup (a.reverse++x) []) (a.length+1) := by
  induction a generalizing x with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c a ih =>
    have h := ih (c::x)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem finish {x z : L} (len : x.length=z.length) :
    Runs rule .wipe (setup x z) .done (setup z []) (2*x.length+2) := by
  have h := (wipe len []).trans (send [] (z.reverse++[]))
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h
  exact h.mono (by omega)

end Frame
end BitTape.Replay
#print axioms BitTape.Replay.Frame.finish
