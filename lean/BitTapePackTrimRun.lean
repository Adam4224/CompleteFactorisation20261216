module

public import BitTapePackTrim

@[expose] public section

/-! Complete narrowing, swap and orientation of every edge.
The unary final width is retained as a dimension parameter. -/
namespace BitTape.Packing.Trim
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 18000

open Orient (raw right raw_cons)
variable {u w : ℕ}

theorem split_low (h : w≤u) (x : ℕ) :
    bits (low x u)=bits (low x w) ++ bits (digits x w (u-w)) := by
  have aux (d i j : ℕ) : digits x d (i+j)=digits x d i ++ digits x (d+i) j := by
    induction i generalizing d with
    | zero => simp [digits]
    | succ i ih =>
      rw [Nat.succ_add,digits,ih,digits,List.cons_append,show d+1+i=d+(i+1) by omega]
  have eq := aux 0 w (u-w)
  rw [Nat.add_sub_of_le h,zero_add] at eq
  simp only [bits,low,eq,List.map_append]

theorem first (h : w≤u) (i : ℕ) (s y : L) :
    Runs rule .row (bank (bits (low i u) ++ .mark::.sep::s) (tally w) [] [] y)
      .col (bank s (tally w) [] (bits (low i w)) y) (u+w+4) := by
  let a := bits (low i w)
  let q := digits i w (u-w)
  have al : a.length=w := by simp [a,bits,low]
  have t := row a (bits q ++ .mark::.sep::s) [] y
  rw [al,List.append_nil] at t
  have b : Runs rule .sep (bank (.sep::s) [] a.reverse [] y)
      .restore (bank s [] a.reverse [] y) 1 := Runs.one rfl (by intro x;cases x <;> rfl)
  have c := restore s a.reverse [] y 0
  rw [List.length_reverse,al,Nat.add_zero,List.reverse_reverse,List.append_nil] at c
  rw [split_low h,List.append_assoc]
  exact (((t.trans (skipR q (.sep::s) a.reverse y)).trans b).trans c).mono (by
    rw [show q.length=u-w from digits_length _ _ _];omega)

theorem second (h : w≤u) (j : ℕ) (a s y : L) (al : a.length=w) :
    Runs rule .col (bank (bits (low j u) ++ .last::s) (tally w) [] a y)
      .start (bank s (tally w) [] []
        (.last::(a.reverse ++ .sep::.mark::((bits (low j w)).reverse++y)))) (u+w+4) := by
  let b := bits (low j w)
  let q := digits j w (u-w)
  have bl : b.length=w := by simp [b,bits,low]
  have t := col b (bits q ++ .last::s) y a
  rw [bl] at t
  let r := Cell.mark::(b.reverse++y)
  have d : Runs rule .split (bank s [] [] a r) .emit (bank s [] [] a (.sep::r)) 1 :=
    Runs.one rfl (by intro x;cases x <;> rfl)
  have c := emit s a (.sep::r) 0
  rw [al,Nat.add_zero] at c
  rw [split_low h,List.append_assoc]
  exact (((t.trans (skipC q s (b.reverse++y) a)).trans d).trans c).mono (by
    rw [show q.length=u-w from digits_length _ _ _];omega)

theorem right_eq (w i j : ℕ) : right w i j=bits (low j w)++ .mark::.sep::(bits (low i w)++[.last]) :=
  Rank.spec _ _ _

theorem single (h : w≤u) (i j : ℕ) (s y : L) :
    Runs rule .start (bank (right u j i++s) (tally w) [] [] y)
      .start (bank s (tally w) [] [] ((right w i j).reverse++y)) (2*u+2*w+9) := by
  have a : Runs rule .start (bank (right u j i++s) (tally w) [] [] y)
      .row (bank (right u j i++s) (tally w) [] [] y) 1 := by
    rw [right_eq,List.append_assoc]
    cases bits (low i u) <;> exact Runs.one rfl (by intro q;cases q <;> rfl)
  have b := first h i (bits (low j u)++ .last::s) y
  have c := second h j (bits (low i w)) s y (by simp [bits,low])
  simp only [right_eq,List.append_assoc,List.cons_append,List.nil_append,List.reverse_append,
    List.reverse_cons,List.reverse_nil] at a ⊢
  exact ((a.trans b).trans c).mono (by omega)

theorem rewind (w : ℕ) (s y : L) :
    Runs rule .rewind (bank s (tally w) [] [] y)
      .done (setup (y.reverse++s) w) (y.length+1) := by
  induction y generalizing s with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons x xs ih =>
    have a : Runs rule .rewind (bank s (tally w) [] [] (x::xs))
        .rewind (bank (x::s) (tally w) [] [] xs) 1 :=
      Runs.one rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (a.trans (ih (x::s))).mono (by omega)

theorem walk (h : w≤u) (es : List (ℕ×ℕ)) (y : L) :
    Runs rule .start (bank (raw u es) (tally w) [] [] y)
      .done (setup (y.reverse++raw w (es.map Prod.swap)) w)
      (y.length + es.length*(2*u+4*w+12)+2) := by
  induction es generalizing y with
  | nil =>
    have st : Runs rule .start (bank [] (tally w) [] [] y)
        .rewind (bank [] (tally w) [] [] y) 1 := Runs.one rfl (by intro i;cases i <;> rfl)
    exact (st.trans (rewind w [] y)).mono (by simp;omega)
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    have a := single h i j (raw u es) y
    have b := ih ((right w i j).reverse++y)
    rw [List.reverse_append,List.reverse_reverse,List.append_assoc] at b
    rw [raw_cons,List.map_cons,Prod.swap_prod_mk,raw_cons,List.length_cons,Nat.succ_mul]
    exact (a.trans b).mono (by
      rw [List.length_append,List.length_reverse,Orient.length_right];omega)

def block := (Sweep.identity Port).call rule .start .done (fun _=>rfl)
def price (u w n : ℕ) := n*(2*u+4*w+12)+2

theorem run (h : w≤u) (es : List (ℕ×ℕ)) :
    block.Exec (setup (raw u es) w) (setup (raw w (es.map Prod.swap)) w)
      (price u w es.length) := by
  have a := walk h es []
  rw [List.length_nil,zero_add,List.reverse_nil,List.nil_append] at a
  exact (Sweep.identity Port).invoke (fun _=>rfl) a (fun _=>rfl) (fun _=>rfl) (by intro j e;cases e)

end BitTape.Packing.Trim
#print axioms BitTape.Packing.Trim.run
