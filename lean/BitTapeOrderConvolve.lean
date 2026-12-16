module

public import BitTapeOrderWordStream

@[expose] public section

/-! One high-to-low row of the recursive schoolbook product. The previous
result is shifted by two pushes and its unpaired high terms are never read. -/
namespace BitTape.Order.Stream
open LiteralPublicOrder BitPublicOrderClock
open BitTape.Order.Add (term Port)


namespace Convolution
inductive Bank where
  | p | q | accum | x | work | rev
  deriving DecidableEq

instance : Fintype Bank where
  elems := {.p,.q,.accum,.x,.work,.rev}
  complete i := by cases i <;> simp

def tapes (p q a x w r : L) : Store Bank Cell
  | .p => p
  | .q => q
  | .accum => a
  | .x => x
  | .work => w
  | .rev => r

def turn : Link Add.Port Bank where
  toSlot
    | .x => some .p
    | .y => some .rev
    | .out => none
  fromSlot
    | .p => some .x
    | .rev => some .y
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def grab : Link Add.Port Bank where
  toSlot
    | .x => some .rev
    | .y => some .x
    | .out => none
  fromSlot
    | .rev => some .x
    | .x => some .y
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def times : Link Add.Port Bank where
  toSlot
    | .x => some .x
    | .y => some .q
    | .out => some .work
  fromSlot
    | .x => some .x
    | .q => some .y
    | .work => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def plus : Link Add.Port Bank where
  toSlot
    | .x => some .work
    | .y => some .accum
    | .out => none
  fromSlot
    | .work => some .x
    | .accum => some .y
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def binding : Link Bank Port where
  toSlot
    | .p => some .x
    | .q => some .y
    | .accum => some .out
    | .x => none
    | .work => none
    | .rev => none
  fromSlot
    | .x => some .p
    | .y => some .q
    | .out => some .accum
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def padRule (c : Cell) : Rule Bank Cell Bool
  | false,_ => (true,fun i => match i with
    | .accum => .push c
    | _ => .stay)
  | true,_ => (true,fun _ => .stay)

def pad (c : Cell) := (Sweep.identity Bank).call (padRule c) false true (fun _ => rfl)

theorem pad_exec (c : Cell) (p q a x w r : L) :
    (pad c).Exec (tapes p q a x w r) (tapes p q (c::a) x w r) 1 := by
  have h : Runs (padRule c) false (tapes p q a x w r) true (tapes p q (c::a) x w r) 1 :=
    Runs.one rfl (fun i => by cases i <;> rfl)
  exact (Sweep.identity Bank).invoke (fun _ => rfl) h
    (fun _ => rfl) (fun _ => rfl) (by intro i e; cases e)

def shift := (pad .last).seq (pad (.bit false))

theorem shift_exec (q a w r : L) :
    shift.Exec (tapes [] q a [] w r) (tapes [] q (record 0++a) [] w r) 3 :=
  (pad_exec .last [] q a [] w r).seq (pad_exec (.bit false) [] q (.last::a) [] w r)

def row (P : Block Port) : Block Bank :=
  (((grab.subcall (Shift.action .grab)).seq (times.subcall Stream.scale)).seq
    ((Block.clear .x).seq shift)).seq (plus.subcall (Stream.add P))

def live (q a p : Word) := tapes [] (word q) (word a) [] [] (word p).reverse

def next (A : ℕ) (x : ℤ) (q a : Word) := addRun A (scaleRun A x q).1 (0::a)

theorem row_exec {P : Block Port} (hp : AddSpec P) (A : ℕ) (x : ℤ) (q a p : Word) :
    (row P).Exec (live q a (p++[x])) (live q (next A x q a).1 p)
      (2*width x + 4*(scaleRun A x q).2 + 2*(next A x q a).2 + 24) := by
  let r := (word p).reverse
  let s := word (scaleRun A x q).1
  let z1 := tapes [] (word q) (word a) (term x) [] r
  let z2 := tapes [] (word q) (word a) (term x) s r
  let z3 := tapes [] (word q) (word a) [] s r
  let z4 := tapes [] (word q) (record 0++word a) [] s r
  have e : live q a (p++[x]) = tapes [] (word q) (word a) [] [] ((record x).reverse++r) := by
    simp [live,r]
  rw [e]
  have rd := grab.subrun (m:=tapes [] (word q) (word a) [] [] ((record x).reverse++r)) (s:=z1)
    (Shift.grab_exec x p)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have sc := times.subrun (m:=z1) (s:=z2) (scale_exec A x q)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have cl := Block.clear_exec (m:=z2) (s:=z3) .x (a:=term x) rfl rfl
    (by intro i e; cases i <;> first | rfl | contradiction)
  have plus' := plus.subrun (m:=z4) (s:=live q (next A x q a).1 p)
    (add_exec hp A (scaleRun A x q).1 (0::a))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have w : (term x).length = width x := Add.term_length _
  have g := scale_lengths A x q
  unfold next
  exact (((rd.seq sc).seq (cl.seq (shift_exec _ _ _ _))).seq plus').mono (by omega)

theorem rows {P : Block Port} (hp : AddSpec P) (A : ℕ) (p q r : Word)
    {v : Store Bank Cell} {n : ℕ}
    (h : ((row P).loop .rev).Exec (live q (convolveRun A p q).1 r) v n) :
    ((row P).loop .rev).Exec (live q [] (r++p)) v
      (2*(word p).length+24*(convolveRun A p q).2+n) := by
  induction p generalizing r n with
  | nil =>
    rw [List.append_nil]
    exact h.mono (by omega)
  | cons x p ih =>
    have step := row_exec hp A x q (convolveRun A p q).1 r
    have test : live q (convolveRun A p q).1 (r++[x]) .rev ≠ [] := by
      change (word (r++[x])).reverse ≠ []
      simp [record,term,Rect.Signed.tape]
    have more := ih (r++[x]) (step.iter test h)
    rw [List.append_assoc,List.singleton_append] at more
    simp only [convolveRun,word_cons,List.length_append,record_length]
    unfold next at more
    exact more.mono (by omega)

def block (P : Block Port) :=
  binding.subcall ((turn.subcall (Shift.action (.turn false))).seq ((row P).loop .rev))

end Convolution

open Convolution

def convolve := Convolution.block

theorem convolve_exec {P : Block Port} (hp : AddSpec P) (A : ℕ) (p q : Word) :
    (convolve P).Exec (Add.bank (word p) (word q) [])
      (Add.bank [] (word q) (word (convolveRun A p q).1))
      (3*(word p).length+24*(convolveRun A p q).2+3) := by
  have start := Shift.turn_exec (word p) [] []
  rw [List.append_nil] at start
  have prep := turn.subrun (m:=tapes (word p) (word q) [] [] [] []) (s:=live q [] p) start
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have iter := rows hp A p q [] (Block.exit _ rfl)
  have run := prep.seq iter
  apply Block.Exec.mono (binding.subrun run (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e))
  omega

theorem convolve_length (A : ℕ) (p q : Word) (ne : q ≠ []) :
    (word p).length+1 ≤ (convolveRun A p q).2 := by
  induction p with
  | nil => simp [convolveRun]
  | cons x p ih =>
    have le : width x + 1 ≤ (scaleRun A x q).2 := by
      cases q with
      | nil => contradiction
      | cons y q =>
        have b := mul_base A x y
        rw [scaleRun]
        simp only
        omega
    simp only [word_cons,List.length_append,record_length,convolveRun]
    omega

theorem convolve_paid {P : Block Port} (hp : AddSpec P) (A : ℕ) (p q : Word) (ne : q ≠ []) :
    (convolve P).Paid (Add.bank (word p) (word q) [])
      (Add.bank [] (word q) (word (convolveRun A p q).1))
      (54*(convolveRun A p q).2) := by
  have l := convolve_length A p q ne
  have h := (convolve_exec hp A p q).mono (k:=27*(convolveRun A p q).2) (by omega)
  simpa only [← Nat.mul_assoc] using h.paid

end BitTape.Order.Stream
#print axioms BitTape.Order.Stream.convolve_paid
