module

public import BitFlagEmission
public import BitMountParity
public import BitMountKeyCode
public import BitSparsePaidArchive

@[expose] public section

/-! Astra 6.2. Build the reached private and pivot rows in their original
order. A scan of the incident labels sets the width of this row's sort. -/
namespace BitFlagRows
open NativeMixedLedger NativeObservedArchive NativePrintedExtras
open BitFlagEmission (Run)
open BitSparsePaidFold
open PrivateWordProduct (Records)
set_option autoImplicit false
set_option maxHeartbeats 2000000

def largest {α : Type} (width : α→ℕ) : List α→ℕ
  | [] => 3
  | x::tl => max (width x) (largest width tl)

theorem inside {α : Type} (width : α→ℕ) (xs : List α) (x : α) (mem : x∈xs) : width x≤largest width xs := by
  induction xs with
  | nil => simp at mem
  | cons h tl ih =>
    rcases List.mem_cons.mp mem with eq|hit
    · subst x; exact le_max_left _ _
    · exact (ih hit).trans (le_max_right _ _)

theorem largest_le {α : Type} (width : α→ℕ) (xs : List α) (w : ℕ) (tags : 3≤w) (all : ∀x∈xs,width x≤w) :
    largest width xs≤w := by
  induction xs with
  | nil => exact tags
  | cons x tl ih => exact max_le (all x (List.mem_cons_self)) (ih fun y hy=>all y (List.mem_cons_of_mem _ hy))

def row {N s : ℕ} (A : ℕ) (F : Family N s) (j : FieldSlot s) (rs : Records) (priv : Bool) :=
  let raw := BitFlagEmission.emit A F j rs priv
  let sort := BitMountParity.flags (BitMountKeyCode.encode F.probeCount) raw.1
  let size := largest (fun z : MatrixKey F×ZMod 2=>BitArchiveKeys.width F.probeCount z.1) raw.1
  let word := BitMountKeyCode.unit (16*size+A+raw.1.length.size+2)
  (sort.value,raw.2+(sort.work+6*raw.1.length+3)*word)

theorem row_value {N s : ℕ} (A : ℕ) (F : Family N s) (j : FieldSlot s) (rs : Records) (priv : Bool) :
    (row A F j rs priv).1=SparseParityRuns.flags (RetainedColumnCodes.code F.probeCount) (LiteralPublicFlags.emit F j rs priv) := by
  exact (BitMountParity.flags _ _).agrees.trans (congrArg (SparseParityRuns.flags _) (BitFlagEmission.emit_value A F j rs priv))

def rowMap {α β : Type} (run : α→Run β) (xs : List α) : Run (List β) :=
  BitFlagEmission.forget (BitFlagLists.gather (fun x:α=>
    (⟨(run x).1,(run x).2,rfl,le_rfl⟩ : Paid (run x).1 (run x).2)) xs)

theorem rowMap_value {α β : Type} (run : α→Run β) (xs : List α) : (rowMap run xs).1=xs.map (fun x=>(run x).1) :=
  (BitFlagLists.gather _ _).agrees

def flags {N raw s : ℕ} (A : ℕ) (F : Family N s) (rows : NativePhysicalPrepared.Returned raw) (pivots : PivotRows s) :=
  let a := rowMap (fun w=>row A F none w.2 true) rows
  let b := rowMap (fun w=>row A F (some w.2.1) [(w.1,w.2.2)] false) pivots
  let out := BitSparsePaidScan.append a.1 b.1
  (out.value,a.2+b.2+out.work)

theorem flags_value {N raw s : ℕ} (A : ℕ) (F : Family N s) (rows : NativePhysicalPrepared.Returned raw) (pivots : PivotRows s) :
    (flags A F rows pivots).1=BitSparseResidentLayout.archiveFlags F rows pivots := by
  simp only [flags,(BitSparsePaidScan.append _ _).agrees,rowMap_value,row_value]
  rfl

end BitFlagRows
set_option linter.hashCommand false in
#print axioms BitFlagRows.flags_value
