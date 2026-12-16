module

public import BitMountMerge
import all Init.Data.List.Sort.Basic

@[expose] public section

/-! Astra 6.2. One linear split and merge per level of the reached column sort. -/
namespace BitMountSort
open BitSparsePaidFold
set_option autoImplicit false
set_option maxHeartbeats 2800000

abbrev budget (n depth cost : ℕ) := max 1 n*(depth+1)*(cost+32)

theorem mergeSort_step {α : Type} (x y : α) (tl : List α) (le : α → α → Bool) :
    let xs := x :: y :: tl
    let halves := xs.splitAt ((xs.length+1)/2)
    (halves.1.mergeSort le).merge (halves.2.mergeSort le) le = xs.mergeSort le := by
  intro xs halves
  unfold xs
  conv_rhs => rw [List.mergeSort]
  rfl

def sort {α : Type} (r : α→α→Prop) [DecidableRel r] {k : ℕ}
    (cmp : (x y : α)→Paid (decide (r x y)) k)
    (depth : ℕ) (xs : List α) (fits : xs.length≤2^depth) :
    Paid (xs.mergeSort (fun a b => decide (r a b))) (budget xs.length depth k) :=
  match depth,xs with
  | n,[] => by
    refine ⟨[],1,by simp [List.mergeSort],?_⟩
    simp [budget]; nlinarith only [Nat.zero_le k,Nat.zero_le n,Nat.zero_le (n*k)]
  | n,[x] => by
    refine ⟨[x],2,by simp [List.mergeSort],?_⟩
    simp [budget]; nlinarith only [Nat.zero_le k,Nat.zero_le n,Nat.zero_le (n*k)]
  | 0,x::y::tl => by simp at fits
  | level+1,x::y::tl => by
    let input := x::y::tl
    let parts := BitMountMerge.split input
    have info : parts.value.1.length+parts.value.2.length=input.length ∧
        parts.value.2.length≤parts.value.1.length ∧ parts.value.1.length≤parts.value.2.length+1 := by
      rw [parts.agrees]; exact BitMountMerge.balanced input
    have total : 2≤ input.length := by simp [input]
    have cap : input.length≤2^level*2 := by simpa only [pow_succ] using fits
    let a := sort r cmp level parts.value.1 (by omega)
    let b := sort r cmp level parts.value.2 (by omega)
    let joined := BitMountMerge.merge cmp (a.value.length+b.value.length) a.value b.value le_rfl
    refine ⟨joined.value,parts.work+a.work+b.work+joined.work+4*(a.value.length+b.value.length)+6,?_,?_⟩
    · rw [joined.agrees,a.agrees,b.agrees,parts.agrees]
      exact mergeSort_step x y tl _
    · have lenA : a.value.length=parts.value.1.length := by rw [a.agrees,List.length_mergeSort]
      have lenB : b.value.length=parts.value.2.length := by rw [b.agrees,List.length_mergeSort]
      have same := (congrArg₂ (·+·) lenA lenB).trans info.1
      have hs := parts.fits
      have left := a.fits
      have right := b.fits
      have hm := joined.fits
      have l : 1≤parts.value.1.length := by omega
      have q : 1≤parts.value.2.length := by omega
      have ti : 1≤ input.length := by omega
      change _≤budget input.length (level+1) k
      simp only [budget,max_eq_right l,max_eq_right q,max_eq_right ti] at left right ⊢
      have both : parts.value.1.length*((level+1)*(k+32))+
          parts.value.2.length*((level+1)*(k+32))=input.length*((level+1)*(k+32)) :=
        (Nat.add_mul _ _ _).symm.trans (congrArg (·*((level+1)*(k+32))) info.1)
      have mt := congrArg (·*(k+8)) same
      nlinarith only [left,right,hs,hm,both,mt,same,total]

def run {α : Type} (r : α→α→Prop) [DecidableRel r] {k : ℕ}
    (cmp : (x y : α)→Paid (decide (r x y)) k) (xs : List α) :
    Paid (xs.mergeSort (fun a b => decide (r a b))) (budget xs.length xs.length.size k+4*(xs.length+1)) := by
  let p := sort r cmp xs.length.size xs (Nat.lt_size_self _).le
  exact ⟨p.value,p.work+4*(xs.length+1),p.agrees,Nat.add_le_add_right p.fits _⟩

end BitMountSort
set_option linter.hashCommand false in
#print axioms BitMountSort.run
