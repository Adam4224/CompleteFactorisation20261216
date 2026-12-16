module

public import BitTapeTickets
public import BitTapeLookupChronological
public import BitTapeLink

@[expose] public section

/-! From plain chronological IDs to the list of matched replies.
The original order may contain arbitrary permutations and repeats. -/
namespace BitTape.Chrono
open Tickets (plain template)
open Lookup (requests TableFit)
open SparseSequentialJoin (attach Ordered)
open PrivateChronologicalScalars (select)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {V : Type} {w b : ℕ} {ids : List ℕ} {xs : List (ℕ × V)}

abbrev L := List Cell

inductive Stack where
  | ids | width | table | tickets | out | flag
  deriving DecidableEq

instance : Fintype Stack := ⟨{.ids,.width,.table,.tickets,.out,.flag},by intro i;cases i <;> simp⟩

def bank (x q t e o f : L) : Store Stack Cell
  | .ids => x
  | .width => q
  | .table => t
  | .tickets => e
  | .out => o
  | .flag => f

def setup (x q t o : L) := bank x q t [] o []

def issueLink : Link Tickets.Stack Stack where
  toSlot
    | .src => some .ids
    | .counter => some .width
    | .dst => some .tickets
    | _ => none
  fromSlot
    | .ids => some (.src)
    | .width => some (.counter)
    | .tickets => some (.dst)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def fetchLink : Link Lookup.Stack Stack where
  toSlot
    | .edges => some .tickets
    | .values => some .table
    | .result => some .out
    | _ => none
  fromSlot
    | .tickets => some (.edges)
    | .table => some (.values)
    | .out => some (.result)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl


def issue := issueLink.call Tickets.rule Tickets.start Tickets.done Tickets.stopped
def fetch := fetchLink.call Lookup.rule Lookup.start Lookup.done Lookup.stopped
def program := issue.seq fetch

def price (w b q n : ℕ) := 60*(q+n+1)*(w+b+2)^2

theorem price_le (w b q n : ℕ) :
    Tickets.price w q+1+Lookup.price w b q n ≤ price w b q n := by
  apply (Nat.add_le_add_left (Lookup.price_le w b q n) _).trans
  unfold Tickets.price price
  ring_nf
  omega

theorem issue_run (w : ℕ) (ids : List ℕ) (t : L) :
    issue.Exec (setup (plain w ids) (template w) t [])
      (bank (plain w ids) [] t (requests w ids.zipIdx) [] []) (Tickets.price w ids.length) := by
  apply issueLink.invoke Tickets.stopped (Tickets.run w ids)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

theorem fetch_run {rows : List Row}
    (keys : ∀ i ∈ ids, i < 2^w) (count : ids.length ≤ 2^w)
    (fit : TableFit w b rows) (order : Ordered rows) :
    fetch.Exec (bank (plain w ids) [] (output w rows) (requests w ids.zipIdx) [] [])
      (setup (plain w ids) [] (output w rows) (output w (attach ids.zipIdx rows)))
      (Lookup.price w b ids.length rows.length) := by
  apply fetchLink.invoke Lookup.stopped (Lookup.runs_keys keys count fit order)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

theorem run {rows : List Row}
    (keys : ∀ i ∈ ids, i < 2^w) (count : ids.length ≤ 2^w)
    (fit : TableFit w b rows) (order : Ordered rows) :
    program.Exec (setup (plain w ids) (template w) (output w rows) [])
      (setup (plain w ids) [] (output w rows) (output w (attach ids.zipIdx rows)))
      (price w b ids.length rows.length) :=
  ((issue_run w ids _).seq (fetch_run keys count fit order)).mono (price_le _ _ _ _)

theorem ordered (encode : V → List Bool) (order : (xs.map Prod.fst).Pairwise (· < ·)) :
    Ordered (Sparse.payloads encode xs) := by
  have strict : (Sparse.payloads encode xs).Pairwise (fun a b => a.1 < b.1) := by
    simpa only [Sparse.payloads,List.pairwise_map] using order
  exact strict.imp Nat.le_of_lt

theorem fits (encode : V → List Bool)
    (fit : ∀ x ∈ xs, x.1 < 2^w ∧ (encode x.2).length ≤ b) : TableFit w b (Sparse.payloads encode xs) := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  exact fit u hu

def replies (w : ℕ) (encode : V → List Bool) (picked : List (ℕ × V)) :=
  output w (picked.zipIdx.map (fun p => (p.2,encode p.1.2)))

theorem chronological_halts (encode : V → List Bool) {clock : ℕ} {picked : List (ℕ × V)}
    (order : (xs.map Prod.fst).Pairwise (· < ·))
    (hit : (BitPublicFinalClock.selectRun clock ids xs).1 = some picked)
    (keys : ∀ i ∈ ids, i < 2^w) (count : ids.length ≤ 2^w)
    (fit : ∀ x ∈ xs, x.1 < 2^w ∧ (encode x.2).length ≤ b) :
    let table := output w (Sparse.payloads encode xs)
    program.Paid (setup (plain w ids) (template w) table [])
      (setup (plain w ids) [] table (replies w encode picked))
      (2*price w b ids.length xs.length) := by
  intro table
  rw [BitPublicFinalClock.select_value] at hit
  have h := run keys count (fits encode fit) (ordered encode order)
  rw [Lookup.chronological_result encode order hit,Sparse.length_payloads] at h
  exact h.paid

end BitTape.Chrono
#print axioms BitTape.Chrono.chronological_halts
