module

public import BitTapeFieldBridge

@[expose] public section

/-! The inversion loop length is derived from the coefficient itself.
Three saturating pops remove the delimiter and two coefficient positions. -/
namespace BitTape.FieldInverse
open BitTape.Field (word)
open SparseRecoveryCodec (Code)
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

inductive Read where
  | load | restore | one | two | three | done
  deriving DecidableEq

instance : Fintype Read := ⟨{.load,.restore,.one,.two,.three,.done},by intro i; cases i <;> simp⟩

def take (c : Cell) : Stack → Cmd Cell
  | none => .push .mark
  | some none => .pop
  | some (some .aux0) => .push c
  | _ => .stay

def give (c : Cell) : Stack → Cmd Cell
  | some none | some (some .left) | some (some .right) => .push c
  | some (some .aux0) => .pop
  | _ => .stay

def shorten : Stack → Cmd Cell
  | none => .pop
  | _ => .stay

def read : Rule Stack Cell Read
  | .load,h =>
    match h (some none) with
    | some c => (.load,take c)
    | none => (.restore,fun _=>.stay)
  | .restore,h =>
    match h (some (some .aux0)) with
    | some c => (.restore,give c)
    | none => (.one,fun _=>.stay)
  | .one,_ => (.two,shorten)
  | .two,_ => (.three,shorten)
  | .three,_ => (.done,shorten)
  | .done,_ => (.done,fun _=>.stay)

theorem read_stopped : Stopped read .done := fun _=>rfl

def counter (n : ℕ) : L := List.replicate n .mark

theorem load_run (f x a : L) (n : ℕ) :
    Runs read .load (Repeat.pair (counter n) (localStore f x [] [] [] a []))
      .restore (Repeat.pair (counter (n+x.length)) (localStore f [] [] [] [] (x.reverse++a) []))
      (x.length+1) := by
  induction x generalizing n a with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c x ih =>
    have h : Runs read .load (Repeat.pair (counter n) (localStore f (c::x) [] [] [] a []))
        .load (Repeat.pair (counter (n+1)) (localStore f x [] [] [] (c::a) [])) 1 := by
      apply Runs.one rfl
      rintro (_|(_|i)) <;> first | rfl | (cases i <;> rfl)
    simpa [Nat.add_comm 1,Nat.add_assoc] using h.trans (ih (c::a) (n+1))

theorem restore_run (f x a c : L) :
    Runs read .restore (Repeat.pair c (localStore f x x x [] a [])) .one
      (Repeat.pair c (store f (a.reverse++x) (a.reverse++x) (a.reverse++x) [])) (a.length+1) := by
  induction a generalizing x with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d a ih =>
    have h : Runs read .restore (Repeat.pair c (localStore f x x x [] (d::a) []))
        .restore (Repeat.pair c (localStore f (d::x) (d::x) (d::x) [] a [])) 1 := by
      apply Runs.one rfl
      rintro (_|(_|i)) <;> first | rfl | (cases i <;> rfl)
    simpa [Nat.add_comm 1] using h.trans (ih (d::x))

theorem shorten_run (m : Store Core Cell) (n : ℕ) :
    Runs read .one (Repeat.pair (counter (n+1)) m)
      .done (Repeat.pair (counter (n-2)) m) 3 := by
  have h : Runs read .one (Repeat.pair (counter (n+1)) m)
      .two (Repeat.pair (counter n) m) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  have j : Runs read .two (Repeat.pair (counter n) m)
      .three (Repeat.pair (counter (n-1)) m) 1 :=
    .one rfl (by intro i; cases i <;> cases n <;> rfl)
  have l : Runs read .three (Repeat.pair (counter (n-1)) m)
      .done (Repeat.pair (counter (n-2)) m) 1 := by
    rw [show n-2=n-1-1 by omega]
    generalize n-1=t
    exact .one rfl (by intro i; cases i <;> cases t <;> rfl)
  exact (h.trans j).trans l

theorem read_run {k : ℕ} (f : L) (x : Code k) :
    Runs read .load (setup f (word x) []) .done
      (Repeat.pair (counter (k-2)) (store f (word x) (word x) (word x) [])) (2*k+7) := by
  have h := load_run f (word x) [] 0
  have j := restore_run f [] (word x).reverse (counter (k+1))
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,Field.word_length,Nat.zero_add] at h j
  exact ((h.trans j).trans (shorten_run _ k)).mono (by omega)

end BitTape.FieldInverse
#print axioms BitTape.FieldInverse.read_run
