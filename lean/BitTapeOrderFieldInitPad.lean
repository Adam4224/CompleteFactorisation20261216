module

public import BitTapeOrderFieldData

@[expose] public section

/-! Prepare three zero tails. A single local scan sees one delimiter for
each non-leading coefficient and writes a zero record to each tail. -/
namespace BitTape.Order.Field.InitPad
open LiteralPublicOrder (Word)
open BitTape.Order.Stream (L record word)
open BitTape.Order.Lift (Slot Mem put)
open BitPublicOrderClock (width)

inductive Stack where
  | src | p | v | z
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.src,.p,.v,.z}
  complete i := by cases i <;> simp

inductive PC where
  | drop | scan | sign | done
  deriving DecidableEq

instance : Fintype PC where
  elems := {.drop,.scan,.sign,.done}
  complete i := by cases i <;> simp

def tapes (s a b c : L) : Store Stack Cell
  | .src => s
  | .p => a
  | .v => b
  | .z => c

def commands (x y : Cmd Cell) : Stack → Cmd Cell
  | .src => x
  | _ => y

def rule : Rule Stack Cell PC
  | .drop,v =>
    match v .src with
    | some .last => (.scan,commands .pop .stay)
    | some _ => (.drop,commands .pop .stay)
    | none => (.done,commands .stay .stay)
  | .scan,v =>
    match v .src with
    | some .last => (.sign,commands .pop (.push .last))
    | some _ => (.scan,commands .pop .stay)
    | none => (.done,commands .stay .stay)
  | .sign,_ => (.scan,commands .stay (.push (.bit false)))
  | .done,_ => (.done,fun _=>.stay)

theorem stopped : Stopped rule .done := fun _ => rfl

private theorem consume (w : List Bool) (s a b c : L) :
    Runs rule .drop (tapes (bits w ++ .last::s) a b c) .scan (tapes s a b c) (w.length+1) := by
  induction w with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons x w ih =>
    have step : Runs rule .drop (tapes (bits (x::w) ++ .last::s) a b c) .drop
        (tapes (bits w ++ .last::s) a b c) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_left_comm 1] using step.trans ih

def zeros (d : ℕ) := word (List.replicate d 0)

private theorem zeros_succ (d : ℕ) : zeros (d+1)=zeros d++record 0 := by
  simp only [zeros,List.replicate_succ',Stream.word_append,Stream.word_cons,Stream.word_nil,List.append_nil]

private theorem record_zero : record 0=[.bit false,.last] := by decide

private theorem next (w : List Bool) (s a b c : L) :
    Runs rule .scan (tapes (bits w ++ .last::s) a b c) .scan
      (tapes s (record 0++a) (record 0++b) (record 0++c)) (w.length+2) := by
  induction w with
  | nil =>
    rw [record_zero]
    have step : Runs rule .scan (tapes (.last::s) a b c) .sign
        (tapes s (.last::a) (.last::b) (.last::c)) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
    exact step.trans (Runs.one rfl (by intro i; cases i <;> rfl))
  | cons x w ih =>
    have step : Runs rule .scan (tapes (bits (x::w) ++ .last::s) a b c) .scan
        (tapes (bits w ++ .last::s) a b c) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_left_comm 1] using step.trans ih

private theorem scan (p : Word) (a b c : L) :
    Runs rule .scan (tapes (word p) a b c) .done
      (tapes [] (zeros p.length++a) (zeros p.length++b) (zeros p.length++c)) ((word p).length+p.length+1) := by
  induction p generalizing a b c with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons x xs ih =>
    have step := next (Stream.digits x) (word xs) a b c
    rw [←List.singleton_append,←List.append_assoc,←Stream.term_eq,←record,←Stream.word_cons] at step
    have h := step.trans (ih (record 0++a) (record 0++b) (record 0++c))
    simp only [List.length_cons,zeros_succ,List.append_assoc]
    refine h.mono ?_
    have len : (Stream.digits x).length=width x := by simp [Stream.digits,width]
    simp only [len,Stream.word_cons,List.length_append,Stream.record_length]
    omega

def fee (p : Word) := (word p).length+p.length+1

theorem runs (p : Word) (pos : 0<p.length) :
    Runs rule .drop (tapes (word p) [] [] []) .done
      (tapes [] (zeros (p.length-1)) (zeros (p.length-1)) (zeros (p.length-1))) (fee p) := by
  cases p with
  | nil => simp at pos
  | cons x xs =>
    have step := consume (Stream.digits x) (word xs) [] [] []
    rw [←List.singleton_append,←List.append_assoc,←Stream.term_eq,←record,←Stream.word_cons] at step
    have h := step.trans (scan xs [] [] [])
    simp only [List.append_nil] at h
    simp only [List.length_cons,Nat.add_sub_cancel]
    refine h.mono ?_
    have len : (Stream.digits x).length=width x := by simp [Stream.digits,width]
    simp only [fee,len,Stream.word_cons,List.length_append,Stream.record_length,List.length_cons]
    omega

def ports : Link Stack Slot where
  toSlot
    | .src => some 10
    | .p => some 3
    | .v => some 4
    | .z => some 8
  fromSlot i := if i=10 then some .src else if i=3 then some .p else if i=4 then some .v else if i=8 then some .z else none
  forward := by intro i j e; cases i <;> cases e <;> decide
  backward := by intro i j e; split_ifs at e <;> cases e <;> subst i <;> rfl

def block := ports.call rule .drop .done stopped

def staged (m : Mem) (z : L) := put (put (put (put m 10 []) 3 z) 4 z) 8 z

theorem exec (m : Mem) (p : Word) (pos : 0<p.length) (src : m 10=word p)
    (a : m 3=[]) (b : m 4=[]) (c : m 8=[]) :
    block.Exec m (staged m (zeros (p.length-1))) (fee p) := by
  apply ports.invoke stopped (runs p pos)
  · intro i; cases i <;> simp [Link.get,ports,tapes,src,a,b,c]
  · intro i; cases i <;> rfl
  · intro i e
    simp only [ports] at e
    split_ifs at e with z a b c
    simp [staged,put,z,a,b,c]

theorem count_le (p : Word) : p.length≤(word p).length := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,Stream.word_cons,List.length_append,Stream.record_length]
    omega

end BitTape.Order.Field.InitPad
