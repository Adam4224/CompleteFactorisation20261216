module

public import BitTapeDivideCore

@[expose] public section

/-! Selecting the current high dividend coefficient is a sequential scan.
Count delimiters on the way out and again on the way back. The original
polynomial and the residual index survive for the next cancellation. -/
namespace BitTape.Divide.Seek
open BitTape.Field (poly word)
open BitTape.ScaleRun (maskRow)
open SparseRecoveryCodec (Code PolyTape)
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

inductive PC where
  | begin | next | skip | take | load | rewind | done
  deriving DecidableEq

instance : Fintype PC := ⟨{.begin,.next,.skip,.take,.load,.rewind,.done},by intro i; cases i <;> simp⟩

def pass (c : Cell) (select : Bool) := act fun
  | .p => .pop
  | .tmp => if select then .stay else .push c
  | .save => if select then .push c else .stay
  | _ => .stay

def rule : Rule Stack Cell PC
  | .begin,_ => (.next,act fun
    | .count | .high => .pop
    | _ => .stay)
  | .next,h =>
    match h (.inl .high) with
    | none => (.take,idle)
    | some _ => (.skip,act fun
      | .high => .pop
      | _ => .stay)
  | .skip,h =>
    match h (.inl .p) with
    | none => (.done,idle)
    | some .last => (.next,pass .last false)
    | some c => (.skip,pass c false)
  | .take,h =>
    match h (.inl .p) with
    | none => (.done,idle)
    | some .last => (.load,pass .last true)
    | some c => (.take,pass c true)
  | .load,h =>
    match h (.inl .save) with
    | none => (.rewind,idle)
    | some c => (.load,act fun
      | .save => .pop
      | .p | .sel => .push c
      | _ => .stay)
  | .rewind,h =>
    match h (.inl .tmp) with
    | none => (.done,idle)
    | some c => (.rewind,act fun
      | .tmp => .pop
      | .p => .push c
      | .high => if c=.last then .push .mark else .stay
      | _ => .stay)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl
abbrev Run := Runs rule
def st (m : Mem) (p t u x : L) (n : ℕ) :=
  bank {m with p, tmp:=t, save:=u, sel:=x, high:=marks n}

theorem skip (m : Mem) (bs : List Bool) (p t : L) (n : ℕ) :
    Run .skip (st m (maskRow bs++p) t [] [] n)
      .next (st m p ((maskRow bs).reverse++t) [] [] n) (bs.length+1) := by
  induction bs generalizing t with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons b bs ih =>
    have h : Run .skip (st m (maskRow (b::bs)++p) t [] [] n)
        .skip (st m (maskRow bs++p) (.bit b::t) [] [] n) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    simpa [maskRow,bits,Nat.add_comm 1] using h.trans (ih (.bit b::t))

variable {k : ℕ}

theorem advance (m : Mem) (xs : PolyTape k) (p t : L) :
    Run .next (st m (poly xs++p) t [] [] xs.length)
      .take (st m p ((poly xs).reverse++t) [] [] 0) (xs.length*(k+2)+1) := by
  induction xs generalizing t with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons x xs ih =>
    have n : Run .next (st m (word x++(poly xs++p)) t [] [] (xs.length+1))
        .skip (st m (word x++(poly xs++p)) t [] [] xs.length) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    have a := n.trans (skip m (Sparse.encode x) (poly xs++p) t xs.length)
    have b := a.trans (ih ((word x).reverse++t))
    change Run _ (st m ((word x++poly xs)++p) _ _ _ _)
      _ (st m _ ((word x++poly xs).reverse++t) _ _ _) _
    rw [List.append_assoc,List.reverse_append,List.append_assoc,List.length_cons,Nat.succ_mul xs.length]
    exact b.mono (by rw [Sparse.length_encode];omega)

theorem take (m : Mem) (bs : List Bool) (p t u : L) :
    Run .take (st m (maskRow bs++p) t u [] 0)
      .load (st m p t ((maskRow bs).reverse++u) [] 0) (bs.length+1) := by
  induction bs generalizing u with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons b bs ih =>
    have h : Run .take (st m (maskRow (b::bs)++p) t u [] 0)
        .take (st m (maskRow bs++p) t (.bit b::u) [] 0) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    simpa [maskRow,bits,Nat.add_comm 1] using h.trans (ih (.bit b::u))

theorem load (m : Mem) (p t u x : L) :
    Run .load (st m p t u x 0)
      .rewind (st m (u.reverse++p) t [] (u.reverse++x) 0) (u.length+1) := by
  induction u generalizing p x with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons c u ih =>
    have h : Run .load (st m p t (c::u) x 0)
        .load (st m (c::p) t u (c::x) 0) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    simpa [Nat.add_comm 1] using h.trans (ih (c::p) (c::x))

theorem rewind (m : Mem) (p t x : L) (n : ℕ) :
    Run .rewind (st m p t [] x n)
      .done (st m (t.reverse++p) [] [] x (n+t.count .last)) (t.length+1) := by
  induction t generalizing p n with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons c t ih =>
    have h : Run .rewind (st m p (c::t) [] x n)
        .rewind (st m (c::p) t [] x (if c=.last then n+1 else n)) 1 := by
      apply Runs.one rfl
      rintro (i|i) <;> cases i <;> first | rfl | (cases c <;> rfl)
    have z := h.trans (ih (c::p) (if c=.last then n+1 else n))
    cases c <;> simp [Nat.add_assoc,Nat.add_comm 1] at z ⊢ <;> exact z

theorem delimiters (xs : PolyTape k) : (poly xs).count .last = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : Cell.last ∉ bits (Sparse.encode x) := by simp [bits]
    change (word x ++ poly xs).count .last = _
    rw [List.count_append,ih,word,maskRow,List.count_append,List.count_eq_zero_of_not_mem h]
    simp [Nat.add_comm]

def price (k i : ℕ) := 3*(i+1)*(k+2)+5

theorem run (m : Mem) (xs : PolyTape k) (j i : ℕ) (hi : i < xs.length) :
    Run .begin (bank {m with count:=marks (j+1), high:=marks (i+1), p:=poly xs, tmp:=[], save:=[], sel:=[]})
      .done (bank {m with count:=marks j, high:=marks i, p:=poly xs, tmp:=[], save:=[], sel:=word (xs.getD i 0)}) (price k i) := by
  let w := {m with count:=marks j}
  let us := xs.take i
  let v := xs.getD i 0
  let tail := poly (xs.drop (i+1))
  have len : us.length=i := by simp [us,hi.le]
  have full : poly xs = poly us ++ (word v ++ tail) := by
    have e := List.take_append_drop i xs
    rw [List.drop_eq_getElem_cons hi] at e
    have h := congrArg poly e.symm
    simp only [poly,List.flatMap_append,List.flatMap_cons] at h
    unfold us tail v
    rw [List.getD_eq_getElem _ _ hi]
    exact h
  have start : Run .begin (bank {m with count:=marks (j+1),high:=marks (i+1), p:=poly xs,tmp:=[],save:=[],sel:=[]}) .next (st w (poly xs) [] [] [] i) 1 :=
    .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  have h := advance w us (word v++tail) []
  rw [←full,len,List.append_nil] at h
  have a := take w (Sparse.encode v) tail (poly us).reverse []
  rw [List.append_nil,Sparse.length_encode] at a
  have b := load w tail (poly us).reverse (word v).reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,Field.word_length] at b
  have c := rewind w (word v++tail) (poly us).reverse (word v) 0
  rw [List.reverse_reverse,←full,List.count_reverse,delimiters,List.length_reverse,
      Field.poly_length,len,Nat.zero_add] at c
  exact ((((start.trans h).trans a).trans b).trans c).mono (by unfold price; nlinarith)

end BitTape.Divide.Seek
#print axioms BitTape.Divide.Seek.run
