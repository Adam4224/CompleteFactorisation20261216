module

public import BitYMetadataVector
public import BitYMetadataDet

@[expose] public section

/-! A column of the order matrix is an iterated shift modulo the
monic polynomial. Each shift increases the coefficient width by at
most the width of the modulus coefficients plus one. -/
namespace BitYMetadata
open BitXCode BitYCost BitYFeasible LiteralPublicOrder LiteralPublicSquare Polynomial

def column (l : List ℤ) : ℕ → List ℤ
  | 0 => derivativeWord l
  | j+1 => step l (column l j) 0

theorem shift_length {l p : List ℤ} (pos : 0 < l.length) (len : p.length = l.length) :
    (step l p 0).length = l.length := by
  unfold step LiteralPublicOrder.scale
  rw [add_length,List.length_cons,List.length_dropLast,List.length_map,len]
  omega

theorem col_len (l : List ℤ) (pos : 0 < l.length) (j : ℕ) :
    (column l j).length = l.length := by
  induction j with
  | zero => exact List.length_ofFn
  | succ j ih => exact shift_length pos ih

theorem column_order (l : List ℤ) (pos : 0 < l.length) (j : ℕ) :
    inOrder l (column l j) = inOrder l (derivativeWord l)*AdjoinRoot.mk (modulus l) (X^j) := by
  induction j with
  | zero => simp only [column,pow_zero,map_one,mul_one]
  | succ j ih =>
    have red : reduce l (column l j) = column l j :=
      word_eq _ _ _ (reduce_length _ _ pos) (col_len l pos j) (reduce_order _ _ pos)
    have h := reduce_order l (0::column l j) pos
    rw [reduce,red] at h
    rw [column,h,pow_succ,map_mul,← mul_assoc,← ih]
    simp only [inOrder,value,map_zero,zero_add,map_mul,mul_comm]

theorem order_entry (l : List ℤ) (pos : 0 < l.length) (i j : Fin l.length) :
    (column l j.val).getD i.val 0 = BitIntegerProbeCursor.orderMatrix l i j := by
  unfold BitIntegerProbeCursor.orderMatrix
  apply congrArg (fun p : List ℤ => p.getD i.val 0)
  apply word_eq l _ _ (col_len l pos _) (multiply_length _ _ _ pos)
  rw [column_order _ pos,multiply_order _ _ _ pos]
  simp only [inOrder,value_append,value_zeros,List.length_replicate,C_1,mul_one,zero_add]

theorem shift_eq {l p : List ℤ} (pos : 0 < l.length) (len : p.length = l.length) :
    List.ofFn (fun i : Fin l.length =>
      (if i.val = 0 then 0 else p.getD (i.val-1) 0) -
      p.getD (l.length-1) 0 * l.getD i.val 0) = step l p 0 := by
  apply List.ext_getElem (List.length_ofFn.trans (shift_length pos len).symm)
  intro i hi hk
  rw [List.getElem_ofFn,← List.getD_eq_getElem _ 0 hk]
  dsimp only
  rw [← coeff_value (step l p 0),step,value_add,value_scale,
    coeff_add,coeff_C_mul,coeff_value,coeff_value,neg_mul,← sub_eq_add_neg]
  have top : p.getLast?.getD 0 = p.getD (l.length-1) 0 := by
    rw [List.getLast?_eq_getElem?,len]
    rfl
  rw [top]
  cases i with
  | zero => simp
  | succ i =>
    have hi' : i < p.dropLast.length := by
      rw [List.length_dropLast,len]
      rw [List.length_ofFn] at hi
      omega
    rw [List.getD_cons_succ,if_neg (Nat.succ_ne_zero i),Nat.add_sub_cancel,
      List.getD_eq_getElem _ _ hi',List.getElem_dropLast,List.getD_eq_getElem _ _ (by
        rw [List.length_dropLast] at hi'; omega)]

theorem derivative_get (l : List ℤ) (i : Fin l.length) :
    (if i.val+1 = l.length then (1:ℤ) else l.getD (i.val+1) 0) =
    (l++[1]).getD (i.val+1) 0 := by
  rw [List.getD_eq_getElem (l++[1]) _ (by simp)]
  split
  · rename_i h
    simp [h]
  · have hi : i.val+1 < l.length := by omega
    rw [List.getElem_append_left hi,List.getD_eq_getElem _ _ hi]


theorem shift_fits {l p : List ℤ} {W P : ℕ} (pos : 0 < l.length) (len : p.length = l.length)
    (h : fits l W) (v : fits p P) : fits (step l p 0) (P+(W+1)) := by
  rw [← shift_eq pos len]
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  let a := if i.val = 0 then (0:ℤ) else p.getD (i.val-1) 0
  let b := p.getD (l.length-1) 0 * l.getD i.val 0
  have ha : a.natAbs.size ≤ P := by
    dsimp only [a]
    split
    · simp
    · exact fits_get v _
  have hb : b.natAbs.size ≤ P+W :=
    (BitYBird.int_size_mul _ _).trans (Nat.add_le_add (fits_get v _) (fits_get h _))
  change (a-b).natAbs.size ≤ _
  rw [sub_eq_add_neg]
  apply (BitYBird.int_size_add _ _).trans
  rw [Int.natAbs_neg]
  omega

variable {S : Type} {w j : S → ℕ} {e : S → T} {xs ys : S → List ℤ}

theorem Vec.derivative (v : Vec e w xs) (len : Num e w (fun s => (xs s).length)) :
    Vec e w (fun s => derivativeWord (xs s)) := by
  let d := fun s => (xs s).length
  let r := fun u : Index d => u.1
  have b := elemBase e d w
  have i := (elemI e v.length).add (.const 1)
  apply Vec.ofFn len v.length
  have f := Signed.ifeq i (len.bind r b) (.const 1) ((v.bind r b).get i)
  exact (f.mul (BitYMetadata.cast i)).eq (by
    intro u
    dsimp only [r]
    rw [derivative_get,Nat.cast_add,Nat.cast_one])

theorem Vec.shift (v : Vec e w xs) (len : Num e w (fun s => (xs s).length))
    (pos : ∀ s, 0 < (xs s).length) (a : Vec e w ys)
    (eq : ∀ s, (ys s).length = (xs s).length) :
    Vec e w (fun s => step (xs s) (ys s) 0) := by
  let d := fun s => (xs s).length
  let r := fun u : Index d => u.1
  have b := elemBase e d w
  have i := elemI e v.length
  have p := a.bind r b
  have l := v.bind r b
  have fst := Signed.ifeq i (.const 0) (.const 0) (p.get (i.sub (.const 1)))
  have snd := (p.get ((len.bind r b).sub (.const 1))).mul (l.get i)
  refine Vec.eq (Vec.ofFn (F:= fun s i =>
    (if i.val = 0 then 0 else (ys s).getD (i.val-1) 0) -
    (ys s).getD ((xs s).length-1) 0 * (xs s).getD i.val 0) len v.length (fst.sub snd)) ?_
  exact fun s => shift_eq (pos s) (eq s)

theorem Vec.col (v : Vec e w xs) (len : Num e w (fun s => (xs s).length))
    (pos : ∀ s, 0 < (xs s).length) (idx : Num e w j) (lim : Small w j) :
    Vec e w (fun s => column (xs s) (j s)) := by
  obtain ⟨W,sw,hw⟩ := v.width
  obtain ⟨P,sp,hp⟩ := (v.derivative len).width
  have bound := sp.add (lim.mul (sw.add (.const 1)))
  have ok (s : S) (i : ℕ) : fits (column (xs s) i) (P s + i*(W s+1)) := by
    induction i with
    | zero => simpa only [column,zero_mul,add_zero] using hp s
    | succ i ih =>
      rw [column,Nat.succ_mul,← add_assoc]
      exact shift_fits (pos s) (col_len _ (pos s) i) (hw s) ih
  let x := fun s i => vector (column (xs s) i)
  refine ⟨v.length.mono (fun s => (col_len _ (pos s) _).le),
    ⟨_,bound,fun s => ok s _⟩,Fast.iterate (x:=x) idx lim (v.derivative len).fast ?_⟩
  let r := fun u : Index j => u.1
  have b := base e w j x
  have prev : Vec (inputs e j x) (fun u => w u.1) (fun u => column (xs u.1) u.2.val) := by
    refine ⟨(v.length.pull r).mono (fun u => (col_len _ (pos u.1) _).le),
      ⟨_,bound.pull r,?_⟩,state _ _ _ _⟩
    intro u z hz
    exact (ok u.1 u.2.val z hz).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ u.2.isLt.le) _)
  exact ((v.bind r b).shift (len.bind r b) (fun u => pos u.1) prev
    (fun u => col_len _ (pos u.1) _)).fast

theorem Vec.orderDet (v : Vec e w xs) (len : Num e w (fun s => (xs s).length))
    (pos : ∀ s, 0 < (xs s).length) :
    Signed e w (fun s => BitIntegerProbeCursor.determinant (xs s).length
      (BitIntegerProbeCursor.orderMatrix (xs s))) := by
  let d := fun s => (xs s).length
  let r := fun u : Cells d => u.1
  have b := cellBase e d w
  have c := (v.bind r b).col (len.bind r b) (fun u => pos u.1) (cellJ e v.length)
    ((v.length.pull r).mono (fun u => u.2.2.isLt.le))
  apply det len v.length
  exact (c.get (cellI e v.length)).eq (fun u => order_entry _ (pos u.1) _ _)

end BitYMetadata

set_option linter.hashCommand false in
#print axioms BitYMetadata.Vec.orderDet
