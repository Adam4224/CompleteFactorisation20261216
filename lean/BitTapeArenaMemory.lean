module

public import BitTapeArena

@[expose] public section

/-! A data-independent controller for reading and replacing unary
fields and extending a table by one empty field. Store to null discards
the new word. All searches begin and end at address zero. -/
namespace BitTape.Arena.Memory
set_option maxHeartbeats 2500000

inductive Stack where
  | src | addr | data | stash
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.src,.addr,.data,.stash},by intro i; cases i <;> simp⟩

inductive PC where
  | find | read | replace | discard | erase | write | append | rewind | done
  deriving DecidableEq

instance : Fintype PC :=
  ⟨{.find,.read,.replace,.discard,.erase,.write,.append,.rewind,.done},by intro i; cases i <;> simp⟩

def bank {α : Type} (x a d t : α) : Stack → α
  | .src => x
  | .addr => a
  | .data => d
  | .stash => t

def setup (x a d : L) := bank x a d []
def idle : Stack → Cmd Cell := fun _ => .stay

def rule (store : Bool) : Rule Stack Cell PC
  | .replace,v => (if (v .addr).isSome then .find else .discard,idle)
  | .discard,v =>
    match v .data with
    | none => (.done,idle)
    | some _ => (.discard,bank .stay .stay .pop .stay)
  | .find,v =>
    match v .addr with
    | none => (if store then .erase else .read,idle)
    | some _ =>
      match v .src with
      | none => (.done,idle)
      | some c => (.find,bank .pop (if c=.last then .pop else .stay) .stay (.push c))
  | .read,v =>
    match v .src with
    | some .mark => (.read,bank .pop .stay (.push .mark) (.push .mark))
    | _ => (.rewind,idle)
  | .erase,v =>
    match v .src with
    | some .mark => (.erase,bank .pop .stay .stay .stay)
    | _ => (.write,idle)
  | .write,v =>
    match v .data with
    | none => (.rewind,idle)
    | some _ => (.write,bank (.push .mark) .stay .pop .stay)
  | .append,v =>
    match v .src with
    | some c => (.append,bank .pop .stay .stay (.push c))
    | none => (.rewind,bank (.push .last) .stay .stay .stay)
  | .rewind,v =>
    match v .stash with
    | none => (.done,idle)
    | some c => (.rewind,bank (.push c) .stay .stay .pop)
  | .done,_ => (.done,idle)

theorem stopped (mode : Bool) : Stopped (rule mode) .done := fun _ => rfl

abbrev Run (mode : Bool) := Runs (rule mode)

theorem rewind (mode : Bool) (x d t : L) :
    Run mode .rewind (bank x [] d t) .done (setup (t.reverse ++ x) [] d) (t.length+1) := by
  induction t generalizing x with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c t ih =>
    have h : Run mode .rewind (bank x [] d (c::t)) .rewind (bank (c::x) [] d t) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.one_add] using h.trans (ih _)

theorem append_scan (x t : L) :
    Run false .append (bank x [] [] t) .rewind (bank [.last] [] [] (x.reverse ++ t))
      (x.length+1) := by
  induction x generalizing t with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c x ih =>
    have h : Run false .append (bank (c::x) [] [] t) .append (bank x [] [] (c::t)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.one_add] using h.trans (ih _)

theorem append_run (x : L) :
    Run false .append (setup x [] []) .done (setup (x ++ [.last]) [] []) (2*x.length+2) := by
  have a := append_scan x []
  rw [List.append_nil] at a
  have h := a.trans (rewind _ _ _ _)
  rw [List.reverse_reverse,List.length_reverse] at h
  exact h.mono (by omega)

theorem skip (mode : Bool) (n p : ℕ) (s d t : L) :
    Run mode .find (bank (record n ++ s) (tally (p+1)) d t)
      .find (bank s (tally p) d ((record n).reverse ++ t)) (n+1) := by
  induction n generalizing t with
  | zero => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | succ n ih =>
    have h : Run mode .find (bank (record (n+1) ++ s) (tally (p+1)) d t)
        .find (bank (record n ++ s) (tally (p+1)) d (.mark::t)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    rw [show record (n+1)=.mark::record n from rfl] at h ⊢
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,Nat.one_add]
      using h.trans (ih _)

def serial (xs : List ℕ) := xs.flatMap record

theorem seek (mode : Bool) (xs : List ℕ) (s d t : L) :
    Run mode .find (bank (serial xs ++ s) (tally xs.length) d t)
      (if mode then .erase else .read) (bank s [] d ((serial xs).reverse ++ t))
      ((serial xs).length+1) := by
  induction xs generalizing t with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons n xs ih =>
    have h := (skip mode n xs.length (serial xs ++ s) d t).trans (ih _)
    simp only [serial,List.flatMap_cons,List.length_cons,List.reverse_append,
      List.length_append,length_record,List.append_assoc] at h ⊢
    exact h.mono (by omega)

end BitTape.Arena.Memory
#print axioms BitTape.Arena.Memory.seek
