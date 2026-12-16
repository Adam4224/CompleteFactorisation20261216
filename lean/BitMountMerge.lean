module

public import BitSparsePaidFold
public import SparseOrderedColumns

@[expose] public section

/-! Astra 6.2. Merge and split bounds for compacting the columns emitted
by a reached archive. The comparator supplies its own operand price. -/
namespace BitMountMerge
open BitSparsePaidFold
set_option autoImplicit false
set_option maxHeartbeats 1600000

def merge {α : Type} {cmp : α→α→Bool} {k : ℕ} (compare : (x y : α)→Paid (cmp x y) k)
    (fuel : ℕ) (xs ys : List α) (room : xs.length+ys.length≤fuel) :
    Paid (List.merge xs ys cmp) ((xs.length+ys.length)*(k+8)+1) :=
  match fuel,xs,ys with
  | _,[],r => by
    exact ⟨r,1,(List.nil_merge (le := cmp) r).symm,Nat.le_add_left 1 _⟩
  | _,x::l,[] => by
    exact ⟨x::l,1,(List.merge_right (le := cmp) _).symm,Nat.le_add_left 1 _⟩
  | 0,x::l,y::r => by simp at room
  | n+1,x::l,y::r => by
    let p := compare x y
    have hp := p.fits
    match eq : p.value with
    | true =>
      let z := merge compare n l (y::r) (by simp only [List.length_cons,Nat.succ_eq_add_one] at room ⊢; omega)
      refine ⟨x::z.value,p.work+z.work+8,?_,?_⟩
      · rw [List.cons_merge_cons_pos cmp l r (p.agrees.symm.trans eq),z.agrees]
      · have hz := z.fits
        simp only [List.length_cons,Nat.succ_eq_add_one] at hz ⊢
        nlinarith only [hz,hp]
    | false =>
      let z := merge compare n (x::l) r (by simp only [List.length_cons,Nat.succ_eq_add_one] at room ⊢; omega)
      refine ⟨y::z.value,p.work+z.work+8,?_,?_⟩
      · have ne : ¬cmp x y=true := by rw [←p.agrees,eq]; decide
        rw [List.cons_merge_cons_neg cmp l r ne,z.agrees]
      · have hz := z.fits
        simp only [List.length_cons,Nat.succ_eq_add_one] at hz ⊢
        nlinarith only [hz,hp]

def cut {α : Type} (n : ℕ) (xs : List α) : Paid (xs.splitAt n) (4*xs.length+1) :=
  match n,xs with
  | 0,l => ⟨([],l),1,by simp,by omega⟩
  | _+1,[] => ⟨([],[]),1,by simp,by simp⟩
  | m+1,x::l => by
    let p := cut m l
    refine ⟨(x::p.value.1,p.value.2),p.work+4,?_,?_⟩
    · rw [p.agrees]
      simp [List.splitAt_eq]
    · have h := p.fits
      rw [List.length_cons]
      omega

/-- Lean's stable merge sort splits into contiguous halves. Charge the
length pass separately from the traversal that copies the first half. -/
def split {α : Type} (xs : List α) : Paid (xs.splitAt ((xs.length+1)/2)) (6*xs.length+1) := by
  let p := cut ((xs.length+1)/2) xs
  refine ⟨p.value,2*xs.length+p.work,p.agrees,?_⟩
  have h := p.fits
  omega

theorem balanced {α : Type} (xs : List α) :
    let halves := xs.splitAt ((xs.length+1)/2)
    halves.1.length+halves.2.length=xs.length ∧
    halves.2.length≤halves.1.length ∧ halves.1.length≤halves.2.length+1 := by
  simp only [List.splitAt_eq,List.length_take,List.length_drop]
  omega

end BitMountMerge
set_option linter.hashCommand false in
#print axioms BitMountMerge.merge
