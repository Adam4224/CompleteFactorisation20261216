module

public import BitTapeOrderReduceCore

@[expose] public section

/-! Rightmost-coefficient extraction uses the current word's own cells
only. Horner reuses the convolution bank, including the emptied input
tape as a temporary reverse stream. -/
namespace BitTape.Order.Stream
open LiteralPublicOrder BitPublicOrderClock
open BitTape.Order.Add (term Port)

namespace Horner
open BitTape.Order.Stream.Convolution (Bank tapes live)


theorem grab_push (x : ℤ) (p : Word) (b : L) :
    (Shift.action .grab).Exec (Add.bank (word (p++[x])).reverse (.last::b) [])
      (Add.bank (word p).reverse (record x++b) []) (width x+2) := by
  have h : (word p).reverse = [] ∨ ∃ t, (word p).reverse = .last :: t := by
    induction p with
    | nil => exact .inl rfl
    | cons a p ih =>
      right
      rcases ih with e|⟨t,e⟩ <;> simp [e,record]
  have t := Shift.collect (digits x).reverse (word p).reverse (.last::b) h
  have s : Runs Shift.rule .grab (Shift.bank (word (p++[x])).reverse (.last::b) [] []) .collect
      (Shift.bank (bits (digits x).reverse ++ (word p).reverse) (.last::b) [] []) 1 := by
    simp [record,term_eq,bits]
    exact Runs.one rfl (fun i => by cases i <;> rfl)
  have e : (digits x).length = width x := by simp [digits,width]
  have r := s.trans t
  simp [bits,e] at r
  apply Shift.act
  rw [word_append,List.reverse_append,word_cons,word_nil,List.append_nil]
  simp only [record,List.append_assoc,List.singleton_append]
  apply r.mono
  omega


def invert : Link Add.Port Bank where
  toSlot
    | .x => some .accum
    | .y => some .p
    | .out => none
  fromSlot
    | .accum => some .x
    | .p => some .y
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def top : Link Add.Port Bank where
  toSlot
    | .x => some .p
    | .y => some .x
    | .out => none
  fromSlot
    | .p => some .x
    | .x => some .y
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def resume : Link Add.Port Bank where
  toSlot
    | .x => some .p
    | .y => some .work
    | .out => none
  fromSlot
    | .p => some .x
    | .work => some .y
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def input : Link Add.Port Bank where
  toSlot
    | .x => some .rev
    | .y => some .work
    | .out => none
  fromSlot
    | .rev => some .x
    | .work => some .y
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def scalar : Link Add.Port Bank where
  toSlot
    | .x => some .x
    | .y => some .q
    | .out => some .accum
  fromSlot
    | .x => some .x
    | .q => some .y
    | .accum => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def cut : Block Bank :=
  ((invert.subcall (Shift.action (.turn false))).seq (top.subcall (Shift.action .grab))).seq
    (resume.subcall (Shift.action (.turn false)))

def merge : Block Bank :=
  ((action .mark).seq (input.subcall (Shift.action .grab))).seq (action .neg)

def mix (P : Block Port) : Block Bank :=
  ((scalar.subcall Stream.scale).seq (Block.clear .x)).seq (Convolution.plus.subcall (Stream.add P))

def row (P : Block Port) := (cut.seq merge).seq (mix P)

def middle (l : Word) (x : ℤ) (p r : Word) := tapes [] (word l) [] (term x) (word p) (word r).reverse

theorem cut_exec (l p r : Word) (x : ℤ) :
    cut.Exec (live l (p++[x]) r) (middle l x p r)
      (2*(word p).length + 2*width x + 7) := by
  let z := (word r).reverse
  let t := tapes (word (p++[x])).reverse (word l) [] [] [] z
  let t' := tapes (word p).reverse (word l) [] (term x) [] z
  have h := Shift.turn_exec (word (p++[x])) [] []
  rw [List.append_nil] at h
  have hd := invert.subrun (m:=live l (p++[x]) r) (s:=t) h
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have h' := Shift.grab_exec x p
  have ge : (record x).reverse++(word p).reverse = (word (p++[x])).reverse := by simp
  rw [ge] at h'
  have hk := top.subrun (m:=t) (s:=t') h'
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have h'' := Shift.turn_exec (word p).reverse [] []
  rw [List.append_nil,List.reverse_reverse] at h''
  have hc := resume.subrun (m:=t') (s:=middle l x p r) h''
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have run := (hd.seq hk).seq hc
  apply run.mono
  simp only [word_append,word_cons,word_nil,List.append_nil,List.length_append,
    List.length_reverse,record_length]
  omega

theorem merge_exec (l p r : Word) (x a : ℤ) :
    merge.Exec (middle l x p (r++[a])) (middle l (-x) (a::p) r) (width a+7) := by
  have start := mark_exec (word l) [] (term x) (word p) (word (r++[a])).reverse
  have inp := input.subrun (m:=tapes [] (word l) [] (term x) (.last::word p) (word (r++[a])).reverse)
    (s:=middle l x (a::p) r) (grab_push a r (word p))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have fin := neg_exec x (word l) [] (word (a::p)) (word r).reverse
  exact ((start.seq inp).seq fin).mono (by omega)

def sum (A : ℕ) (l p : Word) (x : ℤ) := addRun A p (scaleRun A x l).1

theorem mix_exec {P : Block Port} (hp : AddSpec P) (A : ℕ) (l p r : Word) (x : ℤ) :
    (mix P).Exec (middle l x p r) (live l (sum A l p x).1 r)
      (2*(scaleRun A x l).2 + width x + 2*(sum A l p x).2 + 2*(word p).length + 16) := by
  let z := word (scaleRun A x l).1
  let t := tapes [] (word l) z (term x) (word p) (word r).reverse
  let v := tapes [] (word l) z [] (word p) (word r).reverse
  have a := scalar.subrun (m:=middle l x p r) (s:=t) (scale_exec A x l)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have c := Block.clear_exec (m:=t) (s:=v) .x (a:=term x) rfl rfl
    (by intro i e; cases i <;> first | rfl | contradiction)
  have b := Convolution.plus.subrun (m:=v) (s:=live l (sum A l p x).1 r)
    (add_exec hp A p (scaleRun A x l).1) (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have w : (term x).length = width x := Add.term_length _
  unfold sum
  exact ((a.seq c).seq b).mono (by omega)

theorem row_exec {P : Block Port} (hp : AddSpec P) (A : ℕ) (l p r : Word)
    (h : p.length = l.length) (pos : 0<l.length) (a : ℤ) :
    (row P).Exec (live l p (r++[a])) (live l (stepRun A l p a).1 r)
      (10*(stepRun A l p a).2) := by
  have ne : p ≠ [] := by intro e; simp [e] at h; omega
  obtain ⟨q,x,eq⟩ : ∃ q x, p = q++[x] := ⟨p.dropLast,p.getLast ne,(List.dropLast_append_getLast ne).symm⟩
  subst p
  have length : (a::q).length = (scaleRun A (-x) l).1.length := by
    simpa [scale_value,LiteralPublicOrder.scale] using h
  have cost := add_equal_lengths A (a::q) _ length
  simp only [word_cons,List.length_append,record_length] at cost
  have extra : 4*(width x+1) ≤ 4*(A+1)*((q++[x]).length+1)*(width x+1) :=
    Nat.mul_le_mul_right _ (Nat.le_trans (show 4 ≤ 4*(A+1) by omega)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have run := ((cut_exec l q (r++[a]) x).seq (merge_exec l q r x a)).seq
    (mix_exec hp A l (a::q) r (-x))
  have w : width (-x) = width x := by simp [width]
  simp only [w,sum,word_cons,List.length_append,record_length] at run
  have sx : (q++[x]).getLast? = some x := by simp
  simp only [stepRun,sx,List.dropLast_concat,Option.getD_some]
  apply run.mono
  omega

end Horner
end BitTape.Order.Stream
#print axioms BitTape.Order.Stream.Horner.row_exec
