module

public import BitTapeChronoValue

@[expose] public section

/-! An end-to-end chronological selection. A successful empty list is
distinguished from failure by a separate one-cell flag. No assumption
of success, distinct request keys or request order enters the run. -/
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

namespace Select

def strictLink : Link Strict.Stack Stack where
  toSlot
    | .src => some .ids
    | .count => some .width
    | _ => none
  fromSlot
    | .ids => some (.src)
    | .width => some (.count)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def finishLink : Link Finish.Stack Stack where
  toSlot
    | .count => some .width
    | .rows => some .out
    | .flag => some .flag
    | _ => none
  fromSlot
    | .width => some (.count)
    | .out => some (.rows)
    | .flag => some (.flag)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl


def check := strictLink.call Strict.rule .first .done Strict.stopped
def finish := finishLink.call Finish.rule .scan .done Finish.stopped
def program := (Chrono.program.seq check).seq finish

def result (w : ℕ) (table : L) (encode : V → List Bool) :
    Option (List (ℕ × V)) → Store Stack Cell
  | none => bank [] [] table [] [] []
  | some picked => bank [] [] table [] (replies w encode picked) [.mark]

def price (w b q n : ℕ) := 70*(q+n+1)*(w+b+2)^2

theorem priced {q n u a : ℕ} (bound : u≤q*(w+b+3)) (len : a≤2*q) :
    Chrono.price w b q n+1+Strict.price w q+1+(2*u+a+4) ≤ price w b q n := by
  calc
    _ ≤ Chrono.price w b q n+1+Strict.price w q+1+(2*(q*(w+b+3))+2*q+4) := by gcongr
    _ ≤ _ := by unfold Chrono.price Strict.price price; ring_nf; omega

theorem check_run (keys : ∀ i∈ids,i<2^w) (table out : L) :
    check.Exec (setup (plain w ids) [] table out)
      (setup [] (Strict.tally (Strict.required ids)) table out) (Strict.price w ids.length) := by
  apply strictLink.invoke Strict.stopped (Strict.run keys)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

theorem finish_run (encode : V → List Bool)
    (order : (xs.map Prod.fst).Pairwise (·<·)) (ids : List ℕ) (table : L) (w : ℕ) :
    let out := output w (attach ids.zipIdx (Sparse.payloads encode xs))
    finish.Exec (setup [] (Strict.tally (Strict.required ids)) table out)
      (result w table encode (select ids xs)) (2*out.length+Strict.required ids+4) := by
  intro out
  have h := Finish.run w (attach ids.zipIdx (Sparse.payloads encode xs))
    ((length_le ids _).trans (Strict.bounds ids).1)
  rw [Finish.result] at h
  have eq := count_ok (ids:=ids) encode order
  cases hit : select ids xs with
  | none =>
    rw [ite_eq_right (mt eq.mp (by simp [hit]))] at h
    apply finishLink.invoke Finish.stopped h
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro j g; cases j <;> first | rfl | cases g
  | some p =>
    rw [ite_eq_left (eq.mpr ⟨p,hit⟩)] at h
    apply finishLink.invoke Finish.stopped h
    · intro i; cases i <;> rfl
    · rw [Lookup.chronological_result encode order hit]
      intro i; cases i <;> rfl
    · intro j g; cases j <;> first | rfl | cases g

theorem run (clock : ℕ) (encode : V → List Bool)
    (order : (xs.map Prod.fst).Pairwise (·<·))
    (keys : ∀ i∈ids,i<2^w) (count : ids.length≤2^w)
    (fit : ∀ x∈xs,x.1<2^w ∧ (encode x.2).length≤b) :
    let table := output w (Sparse.payloads encode xs)
    program.Exec (setup (plain w ids) (template w) table [])
      (result w table encode (BitPublicFinalClock.selectRun clock ids xs).1)
      (price w b ids.length xs.length) := by
  intro table
  rw [BitPublicFinalClock.select_value]
  let rows := Sparse.payloads encode xs
  have h := Chrono.run keys count (fits encode fit) (ordered encode order)
  rw [Sparse.length_payloads] at h
  have g := check_run keys table (output w (attach ids.zipIdx rows))
  have finish := finish_run encode order ids table w
  have le := output_length (Lookup.attach_fit (Lookup.zip_fit keys count) (fits encode fit))
  have bound := le.trans (Nat.mul_le_mul_right _ (length_le ids rows))
  exact ((h.seq g).seq finish).mono (priced bound (Strict.bounds ids).2)

theorem halts (clock : ℕ) (encode : V → List Bool)
    (order : (xs.map Prod.fst).Pairwise (·<·))
    (keys : ∀ i∈ids,i<2^w) (count : ids.length≤2^w)
    (fit : ∀ x∈xs,x.1<2^w ∧ (encode x.2).length≤b) :
    let table := output w (Sparse.payloads encode xs)
    program.Paid (setup (plain w ids) (template w) table [])
      (result w table encode (BitPublicFinalClock.selectRun clock ids xs).1)
      (2*price w b ids.length xs.length) :=
  (run clock encode order keys count fit).paid

end Select
end BitTape.Chrono
#print axioms BitTape.Chrono.Select.halts
