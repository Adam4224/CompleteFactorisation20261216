module

public import BitTapeScaleMathPhysical

@[expose] public section

/-! Retain the monic polynomial and copy its lower coefficients, high first,
to the modulus stack. One pending cell in finite control suffices to omit
the final leading coefficient. -/
namespace BitTape.FieldWord
open SparseBitPolynomial (Word)
open SparseBitField (seedWord)
open SparseSolverField (Seed)
open SparseBitSeed (search candidates exact_word)
open SparseFieldSeedSearch (picked)
open BitTape.ScaleMath (bit taps)
open BitTape.Column (L modulus)
variable {k : ℕ}

inductive Stack where
  | src | mod | save
  deriving DecidableEq

instance : Fintype Stack := ⟨{.src,.mod,.save},by intro s; cases s <;> simp⟩

inductive PC where
  | copy (prev : Option Cell) | rewind | done
  deriving Fintype, DecidableEq

def bank {α : Type} (x m y : α) : Stack → α
  | .src => x
  | .mod => m
  | .save => y

def idle : Stack → Cmd Cell := fun _=>.stay

def rule : Rule Stack Cell PC
  | .copy prior,h =>
    match h .src with
    | none => (.rewind, idle)
    | some c => (.copy (some c),bank .pop (prior.elim .stay .push) (.push c))
  | .rewind,h =>
    match h .save with
    | some c => (.rewind,bank (.push c) .stay .pop)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl
abbrev Run := Runs rule
def literal (f : Word) := bits (f.map bit)
def cost (k : ℕ) := 2*k+4

theorem copy (p : Option Cell) (xs : L) (top : Cell) (m y : L) :
    Run (.copy p) (bank (xs++[top]) m y) .rewind
      (bank [] (xs.reverse ++ (p.toList ++ m)) (top::(xs.reverse++y)))
      (xs.length+2) := by
  induction xs generalizing p m y with
  | nil =>
    have t : Run (.copy p) (bank [top] m y) (.copy (some top))
        (bank [] (p.toList++m) (top::y)) 1 :=
      .one rfl (by intro i; cases i <;> cases p <;> rfl)
    exact t.trans (.one rfl (by intro i;cases i <;> rfl))
  | cons c xs ih =>
    have t : Run (.copy p) (bank ((c::xs)++[top]) m y) (.copy (some c))
        (bank (xs++[top]) (p.toList++m) (c::y)) 1 :=
      .one rfl (by intro i; cases i <;> cases p <;> rfl)
    simpa [Nat.add_comm 1,Nat.add_assoc] using t.trans (ih (some c) (p.toList++m) (c::y))

theorem rewind (x m y : L) :
    Run .rewind (bank x m y) .done (bank (y.reverse++x) m []) (y.length+1) := by
  induction y generalizing x with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c y ih =>
    have t : Run .rewind (bank x m (c::y)) .rewind (bank (c::x) m y) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    simpa [Nat.add_comm 1] using t.trans (ih (c::x))

theorem run (s : Seed k) :
    let f := seedWord s
    Run (.copy none) (bank (literal f) [] []) .done (bank (literal f) (modulus k f) []) (cost k) := by
  let f := seedWord s
  let m := modulus k f
  have e : literal f = m.reverse ++ [.bit true] := by
    simp only [literal, f, Column.word_taps, bits, List.map_append, m, modulus, List.map_reverse,
      List.map_cons, List.map_nil]
  have h := copy none m.reverse (.bit true) [] []
  simp only [Option.toList_none,List.append_nil,List.reverse_reverse,List.length_reverse] at h
  have t := h.trans (rewind [] m (.bit true::m))
  dsimp only
  rw [e]
  simp only [List.reverse_cons,List.append_nil] at t
  exact t.mono (by simp [m,Column.length_modulus,cost];omega)

theorem halts_selected (pos : 0<k) (f : Word)
    (chosen : search k (candidates k) = some f) (p : ℕ) (stream : Stream) :
    (compile rule .done).Halts stream (enter (.copy none) (bank (literal f) [] []) p)
      (enter .done (bank (literal f) (modulus k f) []) p) (2*cost k) := by
  rw [exact_word k pos] at chosen
  rw [←Option.some.inj chosen]
  exact (run (picked k pos)).halts stopped p stream

end BitTape.FieldWord
#print axioms BitTape.FieldWord.halts_selected
