module

public import BitMountSort

@[expose] public section

/-! Astra 6.2. Sort and deduplicate the actual encountered column codes. -/
namespace BitMountColumns
open BitSparsePaidFold
set_option autoImplicit false
set_option maxHeartbeats 2000000

inductive Test where | lt | le | eq
def Test.run : Test→ℕ→ℕ→Bool
  | .lt,a,b => decide (a<b)
  | .le,a,b => decide (a≤b)
  | .eq,a,b => decide (a=b)

def compare {α : Type} {code : α→ℕ} {k : ℕ} (encode : (x : α)→Paid (code x) k)
    (op : Test) (x y : α) : Paid (op.run (code x) (code y)) (2*k+2) := by
  let a := encode x
  let b := encode y
  refine ⟨op.run a.value b.value,a.work+b.work+2,?_,?_⟩
  · rw [a.agrees,b.agrees]
  · have h := a.fits; have h' := b.fits; omega

def uniqueTail {α : Type} {code : α→ℕ} {k : ℕ} (encode : (x : α)→Paid (code x) k)
    (x : α) (xs : List α) :
    Paid (xs.destutter' (fun a b=>code a<code b) x) (xs.length*(2*k+9)+3) :=
  match xs with
  | [] => by simpa using charge [x] 3
  | y::ys => by
    let p := compare encode .lt x y
    have hp := p.fits
    match test : p.value with
    | true =>
      have keep : code x<code y := of_decide_eq_true (p.agrees.symm.trans test)
      let r := uniqueTail encode y ys
      refine ⟨x::r.value,p.work+r.work+7,?_,?_⟩
      · simp [List.destutter'_cons,keep,r.agrees]
      · have hr := r.fits
        simp only [List.length_cons,Nat.succ_eq_add_one]; nlinarith only [hp,hr]
    | false =>
      have skip : ¬code x<code y := of_decide_eq_false (p.agrees.symm.trans test)
      let r := uniqueTail encode x ys
      refine ⟨r.value,p.work+r.work+7,?_,?_⟩
      · simp [List.destutter'_cons,skip,r.agrees]
      · have hr := r.fits
        simp only [List.length_cons,Nat.succ_eq_add_one]; nlinarith only [hp,hr]

def unique {α : Type} {code : α→ℕ} {k : ℕ} (encode : (x : α)→Paid (code x) k)
    (xs : List α) :
    Paid (xs.destutter (fun a b=>code a<code b)) (xs.length*(2*k+9)+5) :=
  match xs with
  | [] => by simpa using charge ([] : List α) 5
  | x::ys => by
    let p := uniqueTail encode x ys
    refine ⟨p.value,p.work+2,p.agrees,?_⟩
    have hp := p.fits
    simp only [List.length_cons,Nat.succ_eq_add_one]; nlinarith only [hp,Nat.zero_le k]

abbrev bill (n k : ℕ) :=
  BitMountSort.budget n n.size (2*k+2)+4*(n+1)+(n*(2*k+9)+5)

def ordered {α : Type} {code : α→ℕ} {k : ℕ} (encode : (x : α)→Paid (code x) k)
    (xs : List α) : Paid (SparseOrderedColumns.ordered code xs) (bill xs.length k) := by
  let s := BitMountSort.run (fun a b=>code a≤code b) (compare encode .le) xs
  let u := unique encode s.value
  refine ⟨u.value,s.work+u.work,?_,?_⟩
  · rw [u.agrees,s.agrees]; rfl
  · have len : s.value.length=xs.length := by rw [s.agrees,List.length_mergeSort]
    have price := u.fits.trans_eq (congrArg (fun n=>n*(2*k+9)+5) len)
    exact Nat.add_le_add s.fits price

end BitMountColumns
set_option linter.hashCommand false in
#print axioms BitMountColumns.ordered
