module

public import BitTapeRecord

@[expose] public section

/-! Form the one-row validation request and its width templates from
the distinguished index's low-first bits. -/
namespace BitTape.Validate.Query

inductive Stack where
  | index
  | query
  | counter
  | payload
  | scratch
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.index,.query,.counter,.payload,.scratch}
  complete i := by cases i <;> simp

inductive PC where
  | start
  | scan
  | rewind
  | writeKey
  | done
  deriving DecidableEq

instance : Fintype PC where
  elems := {.start,.scan,.rewind,.writeKey,.done}
  complete q := by cases q <;> simp

def store (i q n p s : List Cell) : Store Stack Cell
  | .index => i
  | .query => q
  | .counter => n
  | .payload => p
  | .scratch => s

def actions (i q n p s : Cmd Cell) : Stack → Cmd Cell
  | .index => i
  | .query => q
  | .counter => n
  | .payload => p
  | .scratch => s

def rule : Rule Stack Cell PC
  | .start, _ => (.scan, actions .stay (.push .last) .stay .stay .stay)
  | .scan, v =>
    match v .index with
    | none => (.rewind, actions .stay (.push .sep) .stay .stay .stay)
    | some c => (.scan, actions .pop (.push (.bit false)) (.push (.bit false)) .stay (.push c))
  | .rewind, v =>
    match v .scratch with
    | none => (.writeKey, fun _ => .stay)
    | some c => (.rewind, actions (.push c) .stay .stay .stay .pop)
  | .writeKey, v =>
    match v .index with
    | none => (.done, actions .stay (.push .mark) .stay (.push (.bit false)) .stay)
    | some c => (.writeKey, actions .pop (.push c) .stay .stay .stay)
  | .done, _ => (.done, fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

def zeros (w : ℕ) : List Cell := List.replicate w (.bit false)

theorem zeros_bits (w : ℕ) : zeros w = bits (List.replicate w false) := by
  simp [zeros,bits]

def request (bs : List Bool) : List Cell :=
  .mark :: ((bits bs).reverse ++ .sep :: (zeros bs.length ++ [.last]))

private theorem scan (xs q n p s : List Cell) :
    Runs rule .scan (store xs q n p s) .rewind
      (store [] (.sep :: (zeros xs.length ++ q)) (zeros xs.length ++ n) p (xs.reverse ++ s))
      (xs.length+1) := by
  induction xs generalizing q n s with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c cs ih =>
    have one : Runs rule .scan (store (c :: cs) q n p s) .scan
        (store cs (.bit false :: q) (.bit false :: n) p (c :: s)) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [zeros,List.replicate_succ',List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using
      one.trans (ih (.bit false :: q) (.bit false :: n) (c :: s))

private theorem rewind (i q n p s : List Cell) :
    Runs rule .rewind (store i q n p s) .writeKey (store (s.reverse ++ i) q n p []) (s.length+1) := by
  induction s generalizing i with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c cs ih =>
    have one : Runs rule .rewind (store i q n p (c :: cs)) .rewind (store (c :: i) q n p cs) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: i))

private theorem write_key (i q n p s : List Cell) :
    Runs rule .writeKey (store i q n p s) .done
      (store [] (.mark :: (i.reverse ++ q)) n (.bit false :: p) s) (i.length+1) := by
  induction i generalizing q with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c cs ih =>
    have one : Runs rule .writeKey (store (c :: cs) q n p s) .writeKey (store cs (c :: q) n p s) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: q))

theorem runs (bs : List Bool) :
    Runs rule .start (store (bits bs) [] [] [] []) .done
      (store [] (request bs) (zeros bs.length) [.bit false] []) (3*bs.length+4) := by
  let xs := bits bs
  let q := Cell.sep :: (zeros bs.length ++ [.last])
  have start : Runs rule .start (store xs [] [] [] []) .scan (store xs [.last] [] [] []) 1 :=
    Runs.one rfl (fun i => by cases i <;> rfl)
  have copied := scan xs [.last] [] [] []
  have moved := rewind [] q (zeros bs.length) [] xs.reverse
  have final := write_key xs q (zeros bs.length) [] []
  simp only [xs,bits,List.length_map,List.append_nil] at copied
  simp only [xs,bits,List.reverse_reverse,List.append_nil,List.length_reverse,List.length_map] at moved
  simp only [xs,bits,List.length_map] at final
  exact (((start.trans copied).trans moved).trans final).mono (by omega)

end BitTape.Validate.Query
