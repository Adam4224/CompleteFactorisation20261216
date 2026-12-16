module

public import BitTapeFieldScaleCore

@[expose] public section

namespace BitTape.FieldScale
open BitTape.Field (word literal)
open BitTape.ScaleRun (maskRow)
open SparseRecoveryCodec (Code)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open SparseSequentialBits (prod)
set_option maxRecDepth 18000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3500000
variable {k : ℕ}

theorem read_run (f a s r t z : L) (xs : List Bool) :
    Runs phase .read (bank f a [] [] (maskRow xs++s) r t z [])
      .turn (bank f a [] [] s ((maskRow xs).reverse++r) ((maskRow xs).reverse++t) z [])
      (xs.length+1) := by
  induction xs generalizing r t with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons b xs ih =>
    have h : Runs phase .read (bank f a [] [] (maskRow (b::xs)++s) r t z [])
        .read (bank f a [] [] (maskRow xs++s) (.bit b::r) (.bit b::t) z []) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    simpa [maskRow,bits,Nat.add_comm 1] using h.trans (ih (.bit b::r) (.bit b::t))

theorem turn_run (f a b s r t z : L) :
    Runs phase .turn (bank f a b [] s r t z [])
      .done (bank f a (t.reverse++b) [] s r [] z []) (t.length+1) := by
  induction t generalizing b with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c t ih =>
    have h : Runs phase .turn (bank f a b [] s r (c::t) z [])
        .turn (bank f a (c::b) [] s r t z []) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    simpa [Nat.add_comm 1] using h.trans (ih (c::b))

theorem collect (f a b y s r z : L) (len : b.length=y.length) :
    Runs phase .collect (bank f a b y s r [] z [])
      .done (frame f a s r (y.reverse++z)) (y.length+1) := by
  induction y generalizing b z with
  | nil =>
    have : b=[] := List.length_eq_zero_iff.mp len
    subst b
    exact .one rfl (by intro i;cases i <;> rfl)
  | cons c y ih =>
    cases b with
    | nil => simp at len
    | cons d b =>
      have h : Runs phase .collect (bank f a (d::b) (c::y) s r [] z [])
          .collect (bank f a b y s r [] (c::z) []) 1 :=
        .one rfl (by rintro (i|i) <;> cases i <;> rfl)
      simpa [Nat.add_comm 1] using h.trans (ih b (c::z) (Nat.succ.inj len))

theorem restore (f a s r z : L) :
    Runs phase .restore (frame f a s r z)
      .unwind (frame f a (r.reverse++s) [] z) (r.length+1) := by
  induction r generalizing s with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c r ih =>
    have h : Runs phase .restore (frame f a s (c::r) z)
        .restore (frame f a (c::s) r z) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    simpa [Nat.add_comm 1] using h.trans (ih (c::s))

theorem unwind (f a s z o : L) :
    Runs phase .unwind (bank f a [] [] s [] [] z o)
      .done (setup f a s (z.reverse++o)) (z.length+1) := by
  induction z generalizing o with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c z ih =>
    have h : Runs phase .unwind (bank f a [] [] s [] [] (c::z) o)
        .unwind (bank f a [] [] s [] [] z (c::o)) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    simpa [Nat.add_comm 1] using h.trans (ih (c::o))

def unitPrice (k : ℕ) := FieldMul.price k + 3*k+9

theorem once (field : Seed k) (x y : Code k) (s r z : L) :
    let f := seedWord field
    Runs loop Replay.While.start (frame (literal f) (word x) (word y++s) r z)
      Replay.While.start (frame (literal f) (word x) s ((word y).reverse++r)
        ((word (prod f x y)).reverse++z)) (unitPrice k) := by
  let f := seedWord field
  let a := word x
  let b := word y
  have h := read_run (literal f) a s r [] z (Sparse.encode y)
  rw [List.append_nil,Sparse.length_encode] at h
  have t := turn_run (literal f) a [] s (b.reverse++r) b.reverse z
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at t
  have m := (FieldMul.run field x y).wire wires (frame (literal f) a s (b.reverse++r) z)
  rw [put_mul,put_mul] at m
  have c := collect (literal f) a b (word (prod f x y)) s (b.reverse++r) z
    (by simp [b])
  have block := (((h.trans t).follow phase_stopped m).follow
    (chain_stopped _ _ _ (wires.stopped FieldMul.stopped)) c)
  have go : frame (literal f) a (b++s) r z (.inr .src) ≠ [] := by
    change word y++s ≠ []
    intro e
    have := congrArg List.length e
    simp at this
  exact (Replay.While.once go body_stopped block).mono (by
    simp only [b,Field.word_length,unitPrice]
    omega)

end BitTape.FieldScale
#print axioms BitTape.FieldScale.once
