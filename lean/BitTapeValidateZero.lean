module

public import BitTapeRecord

@[expose] public section

/-! Scan only the data bits when testing a product for zero. The key
bits and separators are consumed without changing the Boolean result. -/
namespace BitTape.Validate.ZeroGate

inductive PC where
  | key (zero : Bool)
  | data (zero : Bool)
  | done (zero : Bool)
  deriving Fintype, DecidableEq

def store (cs : List Cell) : Store Unit Cell := fun _ => cs

def rule : Rule Unit Cell PC
  | .key ok, v =>
    match v () with
    | none => (.done ok, fun _ => .stay)
    | some .sep => (.data ok, fun _ => .pop)
    | some _ => (.key ok, fun _ => .pop)
  | .data ok, v =>
    match v () with
    | some (.bit b) => (.data (ok && !b), fun _ => .pop)
    | some .last => (.key ok, fun _ => .pop)
    | _ => (.done false, fun _ => .stay)
  | .done ok, _ => (.done ok, fun _ => .stay)

theorem stopped (b : Bool) : Stopped rule (.done b) := fun _ => rfl

private theorem skip_key (ok : Bool) (key tail : List Cell) (valid : Cell.sep ∉ key) :
    Runs rule (.key ok) (store (key ++ .sep :: tail)) (.data ok) (store tail) (key.length+1) := by
  induction key with
  | nil => exact Runs.one rfl (fun i => by cases i; rfl)
  | cons c key ih =>
    have notSep : c ≠ .sep := fun eq => valid (eq ▸ List.mem_cons_self)
    have one : Runs rule (.key ok) (store (c :: (key ++ .sep :: tail)))
        (.key ok) (store (key ++ .sep :: tail)) 1 := by
      cases c with
      | sep => exact False.elim (notSep rfl)
      | bit | mark | last => exact Runs.one rfl (fun i => by cases i; rfl)
    simpa [Nat.add_left_comm 1] using one.trans (ih (fun mem => valid (List.mem_cons_of_mem _ mem)))

private theorem scan_data (ok : Bool) (bs : List Bool) (tail : List Cell) :
    Runs rule (.data ok) (store (bits bs ++ .last :: tail))
      (.key (ok && bs.all (fun b => !b))) (store tail) (bs.length+1) := by
  induction bs generalizing ok with
  | nil => simpa [bits] using (show Runs rule (.data ok) (store (.last :: tail)) (.key ok) (store tail) 1 from
      Runs.one rfl (fun i => by cases i; rfl))
  | cons b bs ih =>
    have one : Runs rule (.data ok) (store (.bit b :: (bits bs ++ .last :: tail)))
        (.data (ok && !b)) (store (bits bs ++ .last :: tail)) 1 :=
      Runs.one rfl (fun i => by cases i; rfl)
    simpa [bits,Nat.add_left_comm 1,Bool.and_assoc] using one.trans (ih (ok && !b))

private theorem record (w : ℕ) (x : Row) (ok : Bool) (tail : List Cell) :
    Runs rule (.key ok) (store (ready w x ++ tail)) (.key (ok && x.2.all (fun b => !b))) (store tail)
      (ready w x).length := by
  let head := Cell.mark :: bits (high x.1 w)
  have noSep : Cell.sep ∉ head := by simp [head,bits]
  have key := skip_key ok head (bits x.2 ++ .last :: tail) noSep
  have value := scan_data ok x.2 tail
  have shape : ready w x ++ tail = head ++ .sep :: (bits x.2 ++ .last :: tail) := by
    simp [ready,stage,pack,digits,head,bits,List.append_assoc]
  rw [shape]
  exact (key.trans value).mono (by simp [ready,head,bits,high,low]; omega)

theorem scan (w : ℕ) (xs : List Row) (ok : Bool) :
    Runs rule (.key ok) (store (output w xs)) (.done (ok && xs.all (fun p => p.2.all (fun b => !b))))
      (store []) ((output w xs).length+1) := by
  induction xs generalizing ok with
  | nil => simpa [output,block] using
      (show Runs rule (.key ok) (store []) (.done ok) (store []) 1 from
        Runs.one rfl (fun i => by cases i; rfl))
  | cons x xs ih =>
    change Runs rule (.key ok) (store (ready w x ++ output w xs)) _ _ ((ready w x ++ output w xs).length+1)
    simpa only [List.length_append,List.all_cons,Bool.and_assoc,Nat.add_assoc] using
      (record w x ok (output w xs)).trans (ih (ok && x.2.all (fun b => !b)))

end BitTape.Validate.ZeroGate
