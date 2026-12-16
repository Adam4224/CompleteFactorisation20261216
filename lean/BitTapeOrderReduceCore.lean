module

public import BitTapeOrderConvolve

@[expose] public section

/-! Setting up Horner reduction from the actual modulus coefficient
list, and negating one canonical signed coefficient in place. -/
namespace BitTape.Order.Stream
open LiteralPublicOrder BitPublicOrderClock
open BitTape.Order.Add (term Port)

namespace Horner
open BitTape.Order.Stream.Convolution (Bank tapes live)


inductive PC where
  | zeros | digit | rewind
  | neg | replace (b : Bool)
  | mark | done
  deriving DecidableEq, Fintype

def cmd (q a x w : Cmd Cell) : Bank → Cmd Cell
  | .q => q
  | .accum => a
  | .x => x
  | .work => w
  | _ => .stay

def rule : Rule Bank Cell PC
  | .zeros, v => match v .q with
    | some .last => (.digit,cmd .pop (.push .last) .stay (.push .last))
    | some c => (.zeros,cmd .pop .stay .stay (.push c))
    | none => (.rewind,fun _ => .stay)
  | .digit,_ => (.zeros,cmd .stay (.push (.bit false)) .stay .stay)
  | .rewind,v => match v .work with
    | some c => (.rewind,cmd (.push c) .stay .stay .pop)
    | none => (.done,fun _ => .stay)
  | .neg,v => match v .x with
    | some (.bit b) => (.replace b,cmd .stay .stay .pop .stay)
    | _ => (.done,fun _ => .stay)
  | .replace b,v => (.done,cmd .stay .stay (.push (.bit ((v .x).isSome && !b))) .stay)
  | .mark,_ => (.done,cmd .stay .stay .stay (.push .last))
  | .done,_ => (.done,fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

def action (pc : PC) := (Sweep.identity Bank).call rule pc .done stopped

theorem act {pc : PC} {m s : Store Bank Cell} {n : ℕ}
    (h : Runs rule pc m .done s n) : (action pc).Exec m s n :=
  (Sweep.identity Bank).invoke stopped h (fun _ => rfl) (fun _ => rfl) (by intro i e; cases e)

theorem rewind (q a w r : L) : Runs rule .rewind (tapes [] q a [] w r) .done
    (tapes [] (w.reverse++q) a [] [] r) (w.length+1) := by
  induction w generalizing q with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c w ih =>
    have step : Runs rule .rewind (tapes [] q a [] (c::w) r) .rewind
        (tapes [] (c::q) a [] w r) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (step.trans (ih _)).mono (by omega)

theorem copyRow (bs : List Bool) (q a w r : L) :
    Runs rule .zeros (tapes [] (bits bs ++ .last::q) a [] w r) .zeros
      (tapes [] q (record 0++a) [] ((bits bs ++ [Cell.last]).reverse++w) r) (bs.length+2) := by
  induction bs generalizing w with
  | nil =>
    have s : Runs rule .zeros (tapes [] (.last::q) a [] w r) .digit
        (tapes [] q (.last::a) [] (.last::w) r) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    exact s.trans (Runs.one rfl (fun i => by cases i <;> rfl))
  | cons b bs ih =>
    have s : Runs rule .zeros (tapes [] (bits (b::bs) ++ .last::q) a [] w r) .zeros
        (tapes [] (bits bs ++ .last::q) a [] (.bit b::w) r) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    have t := s.trans (ih _)
    simp [bits] at t ⊢
    exact t.mono (by omega)

def zeros (n : ℕ) : Word := List.replicate n 0

theorem copyRows (l : Word) (a w r : L) :
    Runs rule .zeros (tapes [] (word l) a [] w r) .rewind
      (tapes [] [] (word (zeros l.length)++a) [] ((word l).reverse++w) r)
      ((word l).length+l.length+1) := by
  induction l generalizing a w with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons x l ih =>
    have s := copyRow (digits x) (word l) a w r
    have t := s.trans (ih _ _)
    have e : zeros (l.length+1) = zeros l.length ++ [0] := by
      simp [zeros,List.replicate_succ']
    have d : (digits x).length = width x := by simp [digits,width]
    rw [word_cons,List.length_cons,e,word_append,word_cons,word_nil,List.append_nil,
      List.reverse_append,List.length_append,record_length]
    simp only [record,term_eq,List.append_assoc,List.singleton_append] at t ⊢
    exact t.mono (by omega)

theorem zero_exec (l p : Word) : (action .zeros).Exec (live l [] p)
    (live l (zeros l.length) p) (2*(word l).length+l.length+2) := by
  have h := (copyRows l [] [] (word p).reverse).trans (rewind _ _ _ _)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h
  exact act (h.mono (by omega))

theorem mark_exec (q a x w r : L) : (action .mark).Exec
    (tapes [] q a x w r) (tapes [] q a x (.last::w) r) 1 :=
  act (Runs.one rfl (fun i => by cases i <;> rfl))

private theorem neg_sign (x : ℤ) :
    ((Rect.nat x.natAbs).head?.isSome && !Rect.Signed.sign x) = Rect.Signed.sign (-x) := by
  by_cases h : x=0
  · subst x; rfl
  have g : (Rect.nat x.natAbs).head?.isSome := by
    have len : (Rect.nat x.natAbs).length = x.natAbs.size := by simp [Rect.nat,bits]
    have pos := Nat.size_pos.mpr (Int.natAbs_pos.mpr h)
    cases e : Rect.nat x.natAbs with
    | nil => rw [e,List.length_nil] at len; omega
    | cons => rfl
  rcases lt_or_gt_of_ne h with xlt | xgt
  · simp [g,Rect.Signed.sign,xlt,not_lt.mpr xlt.le]
  · simp [g,Rect.Signed.sign,xgt,not_lt.mpr xgt.le]

theorem neg_exec (x : ℤ) (q a w r : L) : (action .neg).Exec
    (tapes [] q a (term x) w r) (tapes [] q a (term (-x)) w r) 2 := by
  have s : Runs rule .neg (tapes [] q a (term x) w r) (.replace (Rect.Signed.sign x))
      (tapes [] q a (Rect.nat x.natAbs) w r) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
  apply act
  refine s.trans (Runs.one rfl ?_)
  intro i; cases i <;> try rfl
  simp [rule,peek,cmd,tapes,Cmd.act,term,Rect.Signed.tape,neg_sign]

end Horner
end BitTape.Order.Stream
#print axioms BitTape.Order.Stream.Horner.zero_exec
#print axioms BitTape.Order.Stream.Horner.neg_exec
