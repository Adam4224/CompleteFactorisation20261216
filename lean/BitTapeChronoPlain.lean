module

public import BitTapeChronoStrip

@[expose] public section

/-! Unticketed selection for the subsequent arithmetic fold. The
failure state contains neither partial results nor a success flag. -/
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

namespace Plain
def link : Link Bool Stack where
  toSlot b := if b then none else some .out
  fromSlot
    | .out => some false
    | _ => none
  forward := by rintro (_|_) j h <;> cases h; rfl
  backward := by intro j i h;cases j <;> cases h; rfl

def strip := link.call Strip.rule .seek .done Strip.stopped
def program := Select.program.seq strip

def values (encode : V → List Bool) (rs : List (ℕ × V)) :=
  rs.flatMap (fun a=>ScaleRun.maskRow (encode a.2))

def result (table : L) (encode : V → List Bool) :
    Option (List (ℕ × V)) → Store Stack Cell
  | none => bank [] [] table [] [] []
  | some picked => bank [] [] table [] (values encode picked) [.mark]

def price (w b q n : ℕ) := 80*(q+n+1)*(w+b+2)^2

theorem flat_zip (encode : V → List Bool) (p : List (ℕ × V)) (i : ℕ) :
    flat ((p.zipIdx i).map (fun q=>(q.2,encode q.1.2))) = values encode p := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih =>
    rw [List.zipIdx_cons,List.map_cons]
    exact congrArg (ScaleRun.maskRow (encode a.2) ++ ·) (ih (i+1))

theorem strip_run (table flag : L) (w : ℕ) (rows : List Row) :
    strip.Exec (bank [] [] table [] (output w rows) flag)
      (bank [] [] table [] (flat rows) flag) (2*(output w rows).length+2) := by
  apply link.invoke Strip.stopped (Strip.run w rows)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

theorem finish (encode : V → List Bool)
    (order : (xs.map Prod.fst).Pairwise (·<·))
    (keys : ∀ i∈ids,i<2^w) (count : ids.length≤2^w)
    (fit : ∀ x∈xs,x.1<2^w ∧ (encode x.2).length≤b) (table : L) :
    strip.Exec (Select.result w table encode (select ids xs))
      (result table encode (select ids xs)) (2*(ids.length*(w+b+3))+2) := by
  cases hit : select ids xs with
  | none => exact (strip_run table [] w []).mono (by simp [output,block])
  | some p =>
    have h := strip_run table [.mark] w (attach ids.zipIdx (Sparse.payloads encode xs))
    have l := (output_length (Lookup.attach_fit (Lookup.zip_fit keys count) (fits encode fit))).trans
      (Nat.mul_le_mul_right _ (length_le ids _))
    have g := h.mono (Nat.add_le_add_right (Nat.mul_le_mul_left 2 l) 2)
    rw [Lookup.chronological_result encode order hit,flat_zip] at g
    exact g

theorem run (clock : ℕ) (encode : V → List Bool)
    (order : (xs.map Prod.fst).Pairwise (·<·))
    (keys : ∀ i∈ids,i<2^w) (count : ids.length≤2^w)
    (fit : ∀ x∈xs,x.1<2^w ∧ (encode x.2).length≤b) :
    let table := output w (Sparse.payloads encode xs)
    program.Exec (setup (plain w ids) (template w) table [])
      (result table encode (BitPublicFinalClock.selectRun clock ids xs).1)
      (price w b ids.length xs.length) := by
  intro table
  have h := Select.run clock encode order keys count fit
  rw [BitPublicFinalClock.select_value] at h ⊢
  exact (h.seq (finish encode order keys count fit table)).mono (by
    unfold price Select.price;ring_nf;omega)

theorem halts (clock : ℕ) (encode : V → List Bool)
    (order : (xs.map Prod.fst).Pairwise (·<·))
    (keys : ∀ i∈ids,i<2^w) (count : ids.length≤2^w)
    (fit : ∀ x∈xs,x.1<2^w ∧ (encode x.2).length≤b) :
    let table := output w (Sparse.payloads encode xs)
    program.Paid (setup (plain w ids) (template w) table [])
      (result table encode (BitPublicFinalClock.selectRun clock ids xs).1)
      (2*price w b ids.length xs.length) :=
  (run clock encode order keys count fit).paid

end Plain
end BitTape.Chrono
#print axioms BitTape.Chrono.Plain.halts
