module

public import BitTapePick
public import BitTapeChronoRate
public import BitTapeSubcall

@[expose] public section

/-! Stage after a validated binary reply. Scalar selection is safe to
perform eagerly, including the empty query list on a failed solver
reply. Its completion mark is separate from the solver status cell. -/
namespace BitTape.Pick.Stage
open ScaleRun (maskRow)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 16384
variable {X : Type}

open NativeMixedLedger (Archive)
open BitTape.Tickets (template plain)
variable {raw k N : ℕ}

inductive Extra where
  | key | log | scalars | ok
  deriving DecidableEq

instance : Fintype Extra := ⟨{.key,.log,.scalars,.ok},by intro i;cases i <;> simp⟩

abbrev Stack := Pick.Stack ⊕ Extra
abbrev Log (N : ℕ) := List (ℕ × PrivateChronological.Row N)

def bank (v : Store Pick.Stack Cell) (key log scalars ok : L) : Store Stack Cell
  | .inl i => v i
  | .inr .key => key
  | .inr .log => log
  | .inr .scalars => scalars
  | .inr .ok => ok

def pickLink : Link Pick.Stack Stack where
  toSlot i := some (.inl i)
  fromSlot
    | .inl i => some i
    | .inr _ => none
  forward := by intro i j h;cases h;rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

def selectLink : Link Chrono.Stack Stack where
  toSlot
    | .ids => some (.inl .ids)
    | .width => some (.inr .key)
    | .table => some (.inr .log)
    | .out => some (.inr .scalars)
    | .flag => some (.inr .ok)
    | _ => none
  fromSlot
    | .inl .ids => some .ids
    | .inr .key => some .width
    | .inr .log => some .table
    | .inr .scalars => some .out
    | .inr .ok => some .flag
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by rintro (j|j) i h <;> cases j <;> cases h <;> rfl

def choose := pickLink.subcall Pick.program
def lookup := selectLink.subcall Chrono.Plain.program
def program := choose.seq lookup

def width (A : Archive raw k) := Chrono.Scalar.keyWidth (count A) raw

def cost (w W q m n cells b : ℕ) := Pick.price w W q m cells+1+Chrono.Plain.price W b m n

def scalarWords (o : Option (Log N)) : L :=
  Chrono.Plain.values Chrono.Scalar.encode (o.getD [])

def success (o : Option (Log N)) : L := if o.isSome then [.mark] else []

variable (A : Archive raw k) (f : A.Row → List Bool) (xs : Log N)

def initial (w : ℕ) (ans : Answer) :=
  bank (Pick.initial w (source (width A) A f) ans) (template (width A))
    (Chrono.Scalar.table (width A) xs) [] []

def intermediate (ans : Answer) :=
  bank (Pick.result (width A) A f ans) (template (width A))
    (Chrono.Scalar.table (width A) xs) [] []

def reply (ans : Answer) := Pick.bank (source (width A) A f)
  [] [.bit ans.isSome] (bodies f (selected A ans)) []

def result (clock : ℕ) (ans : Answer) :=
  let o := (BitPublicFinalClock.selectRun clock (ids A ans) xs).1
  bank (reply A f ans) [] (Chrono.Scalar.table (width A) xs) (scalarWords o) (success o)

def ticks (w : ℕ) (ans : Answer) :=
  cost w (width A) (ans.getD []).length (count A) xs.length (source (width A) A f).length N.size

theorem choose_run (w : ℕ) (ans : Answer) :
    choose.Exec (initial A f xs w ans) (intermediate A f xs ans)
      (Pick.price w (width A) (ans.getD []).length (count A) (source (width A) A f).length) := by
  apply pickLink.subrun (Pick.run w A f ans (Chrono.Scalar.capacity (count A) raw).2)
  · intro i; rfl
  · intro i; rfl
  · rintro (j|j) h
    · contradiction
    · cases j <;> rfl

theorem lookup_run (clock : ℕ) (ans : Answer) (order : (xs.map Prod.fst).Pairwise (·<·))
    (fit : ∀ x∈xs,x.1<2^width A) :
    lookup.Exec (intermediate A f xs ans) (result A f xs clock ans)
      (Chrono.Plain.price (width A) N.size (count A) xs.length) := by
  obtain ⟨hq,hi⟩ := Chrono.Scalar.capacity (count A) raw
  have sel := Chrono.Scalar.run clock order (fun i h=>(ids_lt A ans i h).trans_le hi)
    ((ids_le A ans).trans hq) fit
  have le : Chrono.Plain.price (width A) N.size (ids A ans).length xs.length ≤
      Chrono.Plain.price (width A) N.size (count A) xs.length := by
    have h := ids_le A ans
    unfold Chrono.Plain.price
    gcongr
  apply selectLink.subrun (sel.mono le)
  · intro i; cases i <;> rfl
  · unfold result
    cases (BitPublicFinalClock.selectRun clock (ids A ans) xs).1 <;> intro i <;> cases i <;> rfl
  · rintro (j|j) h <;> cases j <;> first | rfl | cases h

theorem run (w clock : ℕ) (ans : Answer) (order : (xs.map Prod.fst).Pairwise (·<·))
    (fit : ∀ x∈xs,x.1<2^width A) :
    program.Exec (initial A f xs w ans) (result A f xs clock ans) (ticks A f xs w ans) :=
  (choose_run A f xs w ans).seq (lookup_run A f xs clock ans order fit)

theorem paid (w clock : ℕ) (ans : Answer) (order : (xs.map Prod.fst).Pairwise (·<·))
    (fit : ∀ x∈xs,x.1<2^width A) :
    program.Paid (initial A f xs w ans) (result A f xs clock ans) (2*ticks A f xs w ans) :=
  (run A f xs w clock ans order fit).paid

end BitTape.Pick.Stage
#print axioms BitTape.Pick.Stage.paid
