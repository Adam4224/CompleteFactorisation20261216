module

public import BitTapeRank
public import BitTapeOrientSwap

@[expose] public section

/-! Change the common radix to the true matrix radix. Read the row
field first and retain only the low digits. After the same operation
on the column, emit the retained row as the new payload. -/
namespace BitTape.Packing.Trim
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 18000

abbrev L := List Cell

inductive Port where | src | width | temp | pending | out
  deriving DecidableEq
instance : Fintype Port := ⟨{.src,.width,.temp,.pending,.out}, by intro i;cases i <;> simp⟩
inductive State where
  | start | row | skipR | sep | restore | col | skipC | split | emit | rewind | done
  deriving DecidableEq
instance : Fintype State := ⟨{.start,.row,.skipR,.sep,.restore,.col,.skipC,.split,.emit,.rewind,.done}, by intro i;cases i <;> simp⟩

def bank {A : Type} (s w t b y : A) : Port → A
  | .src => s
  | .width => w
  | .temp => t
  | .pending => b
  | .out => y

def tally (w : ℕ) : L := List.replicate w .mark
def setup (s : L) (w : ℕ) := bank s (tally w) [] [] []

def rule : Rule Port Cell State
  | .start,h => (if (h .src).isSome then .row else .rewind,fun _=>.stay)
  | .row,h =>
    match h .width,h .src with
    | some _,some c => (.row,bank .pop .pop (.push c) .stay .stay)
    | _,_ => (.skipR,fun _=>.stay)
  | .skipR,h =>
    match h .src with
    | some (.bit _) => (.skipR,bank .pop .stay .stay .stay .stay)
    | _ => (.sep,bank .pop .stay .stay .stay .stay)
  | .sep,_ => (.restore,bank .pop .stay .stay .stay .stay)
  | .restore,h =>
    match h .temp with
    | some c => (.restore,bank .stay (.push .mark) .pop (.push c) .stay)
    | _ => (.col,fun _=>.stay)
  | .col,h =>
    match h .width,h .src with
    | some _,some c => (.col,bank .pop .pop .stay .stay (.push c))
    | _,_ => (.skipC,fun _=>.stay)
  | .skipC,h =>
    match h .src with
    | some (.bit _) => (.skipC,bank .pop .stay .stay .stay .stay)
    | _ => (.split,bank .pop .stay .stay .stay (.push .mark))
  | .split,_ => (.emit,bank .stay .stay .stay .stay (.push .sep))
  | .emit,h =>
    match h .pending with
    | some c => (.emit,bank .stay (.push .mark) .stay .pop (.push c))
    | _ => (.start,bank .stay .stay .stay .stay (.push .last))
  | .rewind,h =>
    match h .out with
    | some c => (.rewind,bank (.push c) .stay .stay .stay .pop)
    | _ => (.done,fun _=>.stay)
  | .done,_ => (.done,fun _=>.stay)

theorem row (v s p y : L) :
    Runs rule .row (bank (v++s) (tally v.length) (p) [] (y))
      .skipR (bank (s) ([]) (v.reverse++p) [] (y)) (v.length+1) := by
  induction v generalizing p with
  | nil => exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons x xs ih =>
    have d : Runs rule .row (bank ((x::xs)++s) (tally (x::xs).length) (p) [] (y))
        .row (bank (xs++s) (tally xs.length) (x::p) [] (y)) 1 := by
      rw [List.length_cons,tally,List.replicate_succ]
      exact Runs.one rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (d.trans (ih (x::p))).mono (by omega)

theorem skipR (xs : List Bool) (s p y : L) :
    Runs rule .skipR (bank (bits xs++.mark::s) ([]) (p) [] (y))
      .sep (bank (s) ([]) (p) [] (y)) (xs.length+1) := by
  induction xs with
  | nil => exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons x xs ih =>
    have d : Runs rule .skipR (bank (bits (x::xs)++.mark::s) ([]) (p) [] (y))
        .skipR (bank (bits xs++.mark::s) ([]) (p) [] (y)) 1 :=
      Runs.one rfl (by intro i;cases i <;> rfl)
    exact (d.trans ih).mono (by simp; omega)

theorem col (v s p y : L) :
    Runs rule .col (bank (v++s) (tally v.length) [] (y) (p))
      .skipC (bank (s) ([]) [] (y) (v.reverse++p)) (v.length+1) := by
  induction v generalizing p with
  | nil => exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons x xs ih =>
    have d : Runs rule .col (bank ((x::xs)++s) (tally (x::xs).length) [] (y) (p))
        .col (bank (xs++s) (tally xs.length) [] (y) (x::p)) 1 := by
      rw [List.length_cons,tally,List.replicate_succ]
      exact Runs.one rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (d.trans (ih (x::p))).mono (by omega)

theorem skipC (xs : List Bool) (s p y : L) :
    Runs rule .skipC (bank (bits xs++.last::s) ([]) [] (y) (p))
      .split (bank (s) ([]) [] (y) (.mark::p)) (xs.length+1) := by
  induction xs with
  | nil => exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons x xs ih =>
    have d : Runs rule .skipC (bank (bits (x::xs)++.last::s) ([]) [] (y) (p))
        .skipC (bank (bits xs++.last::s) ([]) [] (y) (p)) 1 :=
      Runs.one rfl (by intro i;cases i <;> rfl)
    exact (d.trans ih).mono (by simp; omega)

theorem restore (s p y z : L) (w : ℕ) :
    Runs rule .restore (bank s (tally w) (p) (y) z)
      .col (bank s (tally (p.length+w)) ([]) (p.reverse++y) z) (p.length+1) := by
  induction p generalizing w y with
  | nil =>
    rw [List.length_nil,zero_add]
    exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons x xs ih =>
    have d : Runs rule .restore (bank s (tally w) (x::xs) (y) z)
        .restore (bank s (tally (w+1)) (xs) (x::y) z) 1 := by
      simp only [tally,List.replicate_succ]
      exact Runs.one rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show xs.length+1+w=xs.length+(w+1) by omega]
    exact (d.trans (ih (x::y) (w+1))).mono (by omega)

theorem emit (s p y : L) (w : ℕ) :
    Runs rule .emit (bank s (tally w) [] (p) (y))
      .start (bank s (tally (p.length+w)) [] ([]) (.last::(p.reverse++y))) (p.length+1) := by
  induction p generalizing w y with
  | nil =>
    rw [List.length_nil,zero_add]
    exact Runs.one rfl (by intro i;cases i <;> rfl)
  | cons x xs ih =>
    have d : Runs rule .emit (bank s (tally w) [] (x::xs) (y))
        .emit (bank s (tally (w+1)) [] (xs) (x::y)) 1 := by
      simp only [tally,List.replicate_succ]
      exact Runs.one rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show xs.length+1+w=xs.length+(w+1) by omega]
    exact (d.trans (ih (x::y) (w+1))).mono (by omega)

end BitTape.Packing.Trim
#print axioms BitTape.Packing.Trim.emit
