module

public import BitTapeRecord

@[expose] public section

/-! Extract a unary offset for the first one in the distinguished
record's payload. An absent bit leaves the two tapes empty. -/
namespace BitTape.Validate.MarkScan

inductive PC where
  | key
  | find
  | afterHit
  | clear
  | done (hit : Bool)
  deriving Fintype, DecidableEq

def store (row marks : List Cell) : Store Bool Cell
  | false => row
  | true => marks

def actions (row marks : Cmd Cell) : Bool → Cmd Cell
  | false => row
  | true => marks

def rule : Rule Bool Cell PC
  | .key, v =>
    match v false with
    | none => (.clear, actions .stay .stay)
    | some .sep => (.find, actions .pop .stay)
    | some _ => (.key, actions .pop .stay)
  | .find, v =>
    match v false with
    | some (.bit false) => (.find, actions .pop (.push .mark))
    | some (.bit true) => (.afterHit, actions .pop .stay)
    | some .last => (.clear, actions .pop .stay)
    | _ => (.done false, actions .stay .stay)
  | .afterHit, v =>
    match v false with
    | none => (.done true, actions .stay .stay)
    | some _ => (.afterHit, actions .pop .stay)
  | .clear, v =>
    match v true with
    | none => (.done false, actions .stay .stay)
    | some _ => (.clear, actions .stay .pop)
  | .done b, _ => (.done b, fun _ => .stay)

theorem stopped (b : Bool) : Stopped rule (.done b) := fun _ => rfl

def tally (index : Option ℕ) (marks : List Cell) : List Cell :=
  match index with
  | none => []
  | some j => List.replicate j .mark ++ marks

private theorem header (pre tail marks : List Cell) (valid : Cell.sep ∉ pre) :
    Runs rule .key (store (pre ++ .sep :: tail) marks) .find (store tail marks) (pre.length+1) := by
  induction pre with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c pre ih =>
    have good : c ≠ .sep := fun e => valid (e ▸ List.mem_cons_self)
    have one : Runs rule .key (store (c :: (pre ++ .sep :: tail)) marks)
        .key (store (pre ++ .sep :: tail) marks) 1 := by
      cases c with
      | sep => exact False.elim (good rfl)
      | bit | mark | last => exact Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [Nat.add_left_comm 1] using one.trans (ih (fun mem => valid (List.mem_cons_of_mem _ mem)))

private theorem after_hit (tail marks : List Cell) :
    Runs rule .afterHit (store tail marks) (.done true) (store [] marks) (tail.length+1) := by
  induction tail with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c tail ih =>
    have one : Runs rule .afterHit (store (c :: tail) marks) .afterHit (store tail marks) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [Nat.add_left_comm 1] using one.trans ih

private theorem clear_marks (marks : List Cell) :
    Runs rule .clear (store [] marks) (.done false) (store [] []) (marks.length+1) := by
  induction marks with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c marks ih =>
    have one : Runs rule .clear (store [] (c :: marks)) .clear (store [] marks) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [Nat.add_left_comm 1] using one.trans ih

private theorem scan (bs : List Bool) (marks : List Cell) :
    Runs rule .find (store (bits bs ++ [.last]) marks) (.done ((bs.findIdx? id).isSome))
      (store [] (tally (bs.findIdx? id) marks)) (2*bs.length+marks.length+2) := by
  induction bs generalizing marks with
  | nil =>
    have one : Runs rule .find (store [.last] marks) .clear (store [] marks) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    exact (one.trans (clear_marks marks)).mono (by simp; omega)
  | cons b bs ih =>
    cases b with
    | false =>
      have one : Runs rule .find (store (.bit false :: (bits bs ++ [.last])) marks)
          .find (store (bits bs ++ [.last]) (.mark :: marks)) 1 :=
        Runs.one rfl (fun i => by cases i <;> rfl)
      have work := one.trans (ih (.mark :: marks))
      rw [List.findIdx?_cons]
      cases e : bs.findIdx? id <;>
        simp only [e,id_eq,Bool.false_eq_true,ite_false,Option.map_none,Option.map_some,Option.isSome_none,
          Option.isSome_some,tally,List.replicate_succ',List.append_assoc,List.singleton_append] at work ⊢ <;>
        exact work.mono (by simp only [List.length_cons,Nat.mul_add,Nat.mul_one]; omega)
    | true =>
      have one : Runs rule .find (store (.bit true :: (bits bs ++ [.last])) marks)
          .afterHit (store (bits bs ++ [.last]) marks) 1 :=
        Runs.one rfl (fun i => by cases i <;> rfl)
      rw [List.findIdx?_cons]
      exact (one.trans (after_hit (bits bs ++ [.last]) marks)).mono (by simp [bits]; omega)

theorem runs (w : ℕ) (bs : List Bool) :
    Runs rule .key (store (input w [(0,bs)]) []) (.done ((bs.findIdx? id).isSome))
      (store [] (tally (bs.findIdx? id) [])) (w+2*bs.length+4) := by
  let pre := bits (low 0 w) ++ [Cell.mark]
  have valid : Cell.sep ∉ pre := by simp [pre,bits]
  have h := header pre (bits bs ++ [.last]) [] valid
  have layout : input w [(0,bs)] = pre ++ .sep :: (bits bs ++ [.last]) := by
    simp [input,block,stage,pack,pre,high,low,BitTape.digits,bits,List.append_assoc]
  rw [layout]
  exact (h.trans (scan bs [])).mono (by simp [pre,bits,low]; omega)

end BitTape.Validate.MarkScan
