module

public import BitSparseScalarSlotTrace

@[expose] public section

/-! Astra 6.2. Compositional receipts for packed sparse operations. A receipt
retains the computed value and scalar work. Its indices are specifications.
The input-dependent scalar work is read from the actual multiplication. -/
namespace BitSparsePaidFold
open BitSparseCorePrice
open SparseSupportTranspose (Table)
open SparseBitPolynomial (Word)
open BitSparseIndexed (tabulate get_tabulate)
set_option autoImplicit false
set_option maxHeartbeats 1000000

structure Paid {α : Type} (want : α) (budget : ℕ) where
  value : α
  work : ℕ
  agrees : value=want
  fits : work≤budget

def charge {α : Type} (x : α) (price : ℕ) : Paid x price :=
  ⟨x,price,rfl,le_rfl⟩

def next {α β : Type} {x : α} {f : α→β} {a b : ℕ} (first : Paid x a)
    (rest : (z : α)→Paid (f z) b) : Paid (f x) (a+b) :=
  let last := rest first.value
  ⟨last.value,first.work+last.work,last.agrees.trans (congrArg f first.agrees),
    Nat.add_le_add first.fits last.fits⟩

def widen {α : Type} {x : α} {a b : ℕ} (p : Paid x a) (h : a≤b) : Paid x b :=
  ⟨p.value,p.work,p.agrees,p.fits.trans h⟩

def castValue {α : Type} {x y : α} {a : ℕ} (p : Paid x a) (h : x=y) : Paid y a :=
  ⟨p.value,p.work,p.agrees.trans h,p.fits⟩

def mul {w : ℕ} (f : Word) (hf : f.length≤w+1) (a b : Packed w) :
    Paid (product f a b) (50*(w+1)^2) :=
  let out := BitSparseScalarSlotTrace.packedProductRun f a b
  let spec := BitSparseScalarSlotTrace.packed_product f a b hf
  ⟨out.1,out.2,spec.1,spec.2⟩

def inv {w : ℕ} (f : Word) (wp : 0<w) (hf : f.length≤w+1) (a : Packed w) :
    Paid (invert f a) (92*(w+1)^3) :=
  let out := BitSparseScalarSlotTrace.packedInverseRun f a
  let spec := BitSparseScalarSlotTrace.packed_inverse f a wp hf
  ⟨out.1,out.2,spec.1,spec.2⟩

/-- Each stored binary coefficient needs two reads, xor and a write.
The other four slots cover index operations and table traversal. -/
def plus {w : ℕ} (a b : Packed w) : Paid (add a b) (8*(w+1)) :=
  charge (tabulate (fun i=>a.get i+b.get i)) _

/-- Both the value and work projections use entries of the same mounted
array. The four accesses per output cover emitting, reading, and writing
the tabulated entries and folding their receipts. -/
def tab {n : ℕ} {α : Type} {f : Fin n→α} {bill : Fin n→ℕ}
    (body : (i : Fin n)→Paid (f i) (bill i)) :
    Paid (tabulate f) (((List.finRange n).map bill).sum+4*n) := by
  let saved := tabulate fun i=>let p := body i; (p.value,p.work)
  have spec (i : Fin n) : (saved.get i).1=f i ∧ (saved.get i).2≤bill i := by
    simpa only [saved,get_tabulate] using And.intro (body i).agrees (body i).fits
  let out := tabulate fun i=>(saved.get i).1
  refine ⟨out,((List.finRange n).map (fun i=>(saved.get i).2)).sum+4*n,?_,?_⟩
  · apply congrArg tabulate
    funext i
    exact (spec i).1
  · apply Nat.add_le_add_right
    generalize List.finRange n=indices
    induction indices with
    | nil => exact le_rfl
    | cons i tail ih =>
      simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add (spec i).2 ih

end BitSparsePaidFold
set_option linter.hashCommand false in
#print axioms BitSparsePaidFold.tab
