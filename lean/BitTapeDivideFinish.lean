module

public import BitTapeDivideCore

@[expose] public section

/-! Truncate the final dividend to the divisor degree and erase the upper
coefficients, inverse and trimmed divisor. -/
namespace BitTape.Divide.Finish
open BitTape.Field (poly word)
open BitTape.ScaleRun (maskRow)
open SparseRecoveryCodec (Code PolyTape)
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

inductive PC where
  | next | skip | take | clear | done
  deriving DecidableEq
instance : Fintype PC := ⟨{.next,.skip,.take,.clear,.done},by intro i;cases i <;> simp⟩

def pass (c : Cell) (select : Bool) := act fun
  | .p => .pop
  | .tmp => if select then .stay else .push c
  | .save => if select then .push c else .stay
  | _ => .stay

def rule : Rule Stack Cell PC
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
    match h (.inl .tmp) with
    | none => (.clear,idle)
    | some z => (.take,act fun
      | .tmp => .pop
      | .r => .push z
      | _ => .stay)
  | .clear,h =>
    match h (.inl .p),h (.inl .inv),h (.inl .den) with
    | none,none,none => (.done,idle)
    | _,_,_ => (.clear,act fun
        | .p | .inv | .den => .pop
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


theorem take (m : Mem) (x y : L) :
    Run .take (bank {m with tmp:=x,r:=y})
      .clear (bank {m with tmp:=[],r:=x.reverse++y}) (x.length+1) := by
  induction x generalizing y with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons z x ih =>
    have h : Run .take (bank {m with tmp:=z::x,r:=y})
        .take (bank {m with tmp:=x,r:=z::y}) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (z::y))).mono (by omega)

def scratch (m : Mem) (x y z : L) := bank {m with p:=x,inv:=y,den:=z}

theorem clear (m : Mem) (x y z : L) :
    Run .clear (scratch m x y z) .done (scratch m [] [] []) (x.length+y.length+z.length+1) := by
  by_cases eq : x=[] ∧ y=[] ∧ z=[]
  · obtain ⟨rfl,rfl,rfl⟩ := eq
    exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  have step : Run .clear (scratch m x y z) .clear (scratch m x.tail y.tail z.tail) 1 := by
    apply Runs.one
    · cases x <;> cases y <;> cases z <;> first | rfl | contradiction
    · intro i
      have cmd : (rule .clear (peek (scratch m x y z))).2 = act (fun
          | .p | .inv | .den => .pop
          | _ => .stay) := by
        cases x <;> cases y <;> cases z <;> first | rfl | simp at eq
      rw [cmd]
      rcases i with i|i <;> cases i <;> rfl
  have lt : x.tail.length+y.tail.length+z.tail.length < x.length+y.length+z.length := by
    simp only [List.length_tail]
    simp only [←List.length_eq_zero_iff] at eq
    omega
  exact (step.trans (clear m x.tail y.tail z.tail)).mono (by omega)
termination_by x.length+y.length+z.length



def price (k n m : ℕ) := (n+m+1)*(4*(k+2))

theorem run (m : Mem) (p b : PolyTape k) (i : Code k) (d : ℕ) (room : d ≤ p.length) :
    Run .next (bank {m with p:=poly p,inv:=word i,den:=poly b,r:=[],high:=marks d,sel:=[],save:=[],tmp:=[]})
      .done (bank {m with p:=[],inv:=[],den:=[],r:=poly (p.take d),high:=[],sel:=[],save:=[],tmp:=[]})
      (price k p.length b.length) := by
  let w := {m with inv:=word i,den:=poly b,r:=[],high:=[],sel:=[],save:=[],tmp:=[]}
  let tail := poly (p.drop d)
  have len : (p.take d).length=d := by simp [room]
  have full : poly (p.take d)++tail=poly p := by
    simpa only [tail,poly,List.flatMap_append] using congrArg poly (List.take_append_drop d p)
  have a := advance w (p.take d) tail []
  rw [full,List.append_nil,len] at a
  have u := take {w with p:=tail} (poly (p.take d)).reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,Field.poly_length,len] at u
  have c := clear {w with r:=poly (p.take d)} tail (word i) (poly b)
  simp only [tail,Field.word_length,Field.poly_length,List.length_drop] at c
  apply ((a.trans u).trans c).mono
  unfold price
  nlinarith [Nat.sub_le p.length d]

end BitTape.Divide.Finish
#print axioms BitTape.Divide.Finish.run
