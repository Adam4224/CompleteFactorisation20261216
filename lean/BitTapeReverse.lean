module

public import BitTapeScaleRunCore
public import BitTapeCompile

@[expose] public section

/-! Reverse a stream of delimited scalar records, preserving the
bit order within each. The rule is independent of both record count
and payload widths. The delimiter belongs to the record. -/
namespace BitTape.Reverse
open BitTape.ScaleRun (maskRow)
abbrev L := List Cell

inductive Stack where
  | src | tmp | dst
  deriving DecidableEq, Repr
instance : Fintype Stack :=
  ⟨{.src,.tmp,.dst},by intro i; cases i <;> simp⟩

inductive PC where
  | read | push | stop
  deriving DecidableEq, Repr
instance : Fintype PC :=
  ⟨{.read,.push,.stop},by intro i; cases i <;> simp⟩

def start : PC := .read
def done : PC := .stop

def bank {α : Type} (x t y : α) : Stack → α
  | .src => x
  | .tmp => t
  | .dst => y

def setup (x y : L) : Store Stack Cell := bank x [] y

def rule : Rule Stack Cell PC
  | .read,h =>
    match h .src with
    | some .last => (.push,bank .pop (.push .last) .stay)
    | some c => (.read,bank .pop (.push c) .stay)
    | none => (.stop,fun _=>.stay)
  | .push,h =>
    match h .tmp with
    | some c => (.push,bank .stay .pop (.push c))
    | none => (.read,fun _=>.stay)
  | .stop,_ => (.stop,fun _=>.stay)

theorem stopped : Stopped rule done := fun _=>rfl

theorem read_run (b : List Bool) (x t y : L) :
    Runs rule .read (bank (maskRow b ++ x) t y)
      .push (bank x ((maskRow b).reverse++t) y) (b.length+1) := by
  induction b generalizing t with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d b ih =>
    have h := ih (.bit d::t)
    rw [show maskRow (d::b) = .bit d :: maskRow b from rfl]
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem push_run (x t y : L) :
    Runs rule .push (bank x t y)
      .read (setup x (t.reverse++y)) (t.length+1) := by
  induction t generalizing y with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c t ih =>
    have h := ih (c::y)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem one_run (b : List Bool) (x y : L) :
    Runs rule start (setup (maskRow b ++ x) y)
      start (setup x (maskRow b ++ y)) (2*b.length+3) := by
  have h := read_run b x [] y
  rw [List.append_nil] at h
  have u := push_run x (maskRow b).reverse y
  rw [List.reverse_reverse,List.length_reverse] at u
  exact (h.trans u).mono (by simp [maskRow,bits]; omega)

def price (xs : List (List Bool)) := 2*(xs.flatMap maskRow).length+xs.length+1

theorem walk (xs : List (List Bool)) (y : L) :
    Runs rule start (setup (xs.flatMap maskRow) y)
      done (setup [] (xs.reverse.flatMap maskRow ++ y)) (price xs) := by
  induction xs generalizing y with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons b xs ih =>
    have h := one_run b (xs.flatMap maskRow) y
    have u := ih (maskRow b++y)
    rw [List.flatMap_cons,List.reverse_cons,List.flatMap_append,List.append_assoc]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact (h.trans u).mono (by
      simp only [price,List.length_cons,List.flatMap_cons,List.length_append]
      have len : (maskRow b).length=b.length+1 := by simp [maskRow,bits]
      omega)

theorem length_rev (xs : List (List Bool)) :
    (xs.reverse.flatMap maskRow).length=(xs.flatMap maskRow).length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.flatMap_cons,List.reverse_cons,List.flatMap_append,List.flatMap_nil,
      List.append_nil,List.length_append,ih]
    omega

theorem price_bound (xs : List (List Bool)) :
    price xs ≤ 3*(xs.reverse.flatMap maskRow).length+1 := by
  have h : xs.length ≤ (xs.flatMap maskRow).length := by
    induction xs with
    | nil => exact le_rfl
    | cons b xs ih =>
      have len : (maskRow b).length=b.length+1 := by simp [maskRow,bits]
      rw [List.length_cons,List.flatMap_cons,List.length_append,len]
      omega
  rw [price,length_rev]
  omega

theorem run (xs : List (List Bool)) :
    Runs rule start (setup (xs.reverse.flatMap maskRow) [])
      done (setup [] (xs.flatMap maskRow)) (price xs) := by
  simpa only [List.reverse_reverse,List.append_nil,price,length_rev,List.length_reverse]
    using walk xs.reverse []

theorem halts (xs : List (List Bool)) (p : ℕ) (r : Stream) :
    (compile rule done).Halts r (enter start (setup (xs.reverse.flatMap maskRow) []) p)
      (enter done (setup [] (xs.flatMap maskRow)) p) (2*price xs) :=
  (run xs).halts stopped p r

end BitTape.Reverse
#print axioms BitTape.Reverse.run
#print axioms BitTape.Reverse.halts
