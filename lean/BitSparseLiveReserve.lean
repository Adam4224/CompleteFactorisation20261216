module

public import BitSparseReceiptedSolve

@[expose] public section

/-! Astra 6.2. A mounted sparse solve reserves one budget from cached
dimensions. Accounting observers do not run in the continuation. -/
namespace BitSparseLiveReserve

open MainInternalChildLoop (Outcome)
open NativeMixedLedger NativeObservedArchive
open SparseSupportTranspose (Table columns)
open SparseSequentialProducts (edges)
open SparseSolverField (width)
open BitSparseIndexed (tabulate)
open BitSparseCoreMounted (area)

set_option maxHeartbeats 4200000

structure Mounted (m c : ℕ) where
  forward : Table m (List (Fin c))
  backward : Table c (List (Fin m))
  visits : ℕ
  counted : visits=(edges forward.get).length+(edges backward.get).length

def fromSupports {m c : ℕ} (rs : Fin m→List (Fin c)) : Mounted m c :=
  let f := tabulate rs
  let b := columns f.get
  let visits := ((List.finRange m).map (fun i=>(f.get i).length)).sum+
    ((List.finRange c).map (fun i=>(b.get i).length)).sum
  ⟨f,b,visits,by simp only [visits,SparseSequentialProducts.edges_length]⟩

def ceiling {m c : ℕ} (M : Mounted m c) (j A : ℕ) : ℕ :=
  409654*(A+1)^5*area m c M.visits j

def solve {m c : ℕ} (M : Mounted m c) (j : ℕ) (bits : List Bool) :
    Option (Option BitSparseReceiptedSolve.Dependency×List Bool) :=
  let q := j+(3*m+c)*width m
  match KalaiExactCoin.readWord q bits with
  | none => none
  | some (w,tail) =>
    some ((BitSparseCoreMounted.run M.forward M.backward j (KalaiExactCoin.encode q w)).1,tail)

theorem solve_value {m c : ℕ} (M : Mounted m c) (j A : ℕ) (bits : List Bool) :
    solve M j bits=(BitSparseReceiptedSolve.resident M.forward M.backward j A bits).result := by
  rw [BitSparseReceiptedSolve.resident_value,BitSparseMountedReceipt.resident_value]
  unfold solve
  dsimp only
  cases KalaiExactCoin.readWord (j+(3*m+c)*width m) bits with
  | none => rfl
  | some p => cases p; rfl

def reserve {m c : ℕ} (M : Mounted m c) (j A remaining : ℕ) (bits : List Bool) :
    Option ((Option BitSparseReceiptedSolve.Dependency×List Bool)×ℕ) :=
  let cap := ceiling M j A
  if cap≤remaining then (solve M j bits).map (fun out=>(out,remaining-cap)) else none

theorem reserve_value {m c : ℕ} (M : Mounted m c) (j A remaining : ℕ) (bits : List Bool)
    (fit : ceiling M j A≤remaining) :
    reserve M j A remaining bits =
      (BitSparseReceiptedSolve.resident M.forward M.backward j A bits).result.map
        (fun out=>(out,remaining-ceiling M j A)) := by simp only [reserve,if_pos fit,solve_value M j A]

theorem reserved_price {m c : ℕ} (M : Mounted m c) (j A : ℕ) (bits : List Bool)
    (hj : j≤A) (hw : width m≤A) :
    (BitSparseReceiptedSolve.resident M.forward M.backward j A bits).work≤ceiling M j A := by
  simpa only [ceiling,M.counted] using
    BitSparseReceiptedSolve.resident_price M.forward M.backward j A bits hj hw

def archive {N raw s : ℕ} (F : Family N s) (pivots : PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j A remaining : ℕ) (bits : List Bool) :
    Option ((ReachedPublicCursor.Public N s×List Bool)×ℕ) :=
  let m := rows.length+pivots.length
  let flags := LiteralPublicFlags.flags F (⟨rows,pivots⟩ : Archive raw s)
  let rs := LatePublicSparseErasure.supports (RetainedColumnCodes.code F.probeCount) flags m
  let M := fromSupports rs
  (reserve M j A remaining bits).map fun ((res,tail),left) =>
    (((match res with | none => .failed | some p => .row (F,pivots,p)),tail),left)

theorem archive_value {N raw s : ℕ} (F : Family N s) (pivots : PivotRows s)
    (rows : NativePhysicalPrepared.Returned raw) (j A remaining : ℕ) (bits : List Bool)
    (fit :
      let m := rows.length+pivots.length
      let flags := LiteralPublicFlags.flags F (⟨rows,pivots⟩ : Archive raw s)
      let rs := LatePublicSparseErasure.supports (RetainedColumnCodes.code F.probeCount) flags m
      ceiling (fromSupports rs) j A≤remaining) :
    (archive F pivots rows j A remaining bits).map Prod.fst=
      BitSparseDirectCursor.solve F id rows j (.row pivots) bits := by
  rw [←BitSparseReceiptedSolve.archive_value F pivots rows j A bits]
  let m := rows.length+pivots.length
  let flags := LiteralPublicFlags.flags F (⟨rows,pivots⟩ : Archive raw s)
  let rs := LatePublicSparseErasure.supports (RetainedColumnCodes.code F.probeCount) flags m
  let M := fromSupports rs
  change ceiling M j A≤remaining at fit
  let attach (x : Option BitSparseReceiptedSolve.Dependency×List Bool) :
      ReachedPublicCursor.Public N s×List Bool :=
    ((match x.1 with | none => .failed | some p => .row (F,pivots,p)),x.2)
  change ((reserve M j A remaining bits).map (fun z=>(attach z.1,z.2))).map Prod.fst=
    (BitSparseReceiptedSolve.resident (tabulate rs) (columns rs) j A bits).result.map attach
  rw [reserve_value M j A remaining bits fit]
  have f : M.forward=tabulate rs := rfl
  have b : M.backward=columns rs := by
    change columns (tabulate rs).get=columns rs
    rw [show (tabulate rs).get=rs from funext (BitSparseIndexed.get_tabulate rs)]
  rw [f,b]
  cases (BitSparseReceiptedSolve.resident (tabulate rs) (columns rs) j A bits).result <;> rfl

end BitSparseLiveReserve

set_option linter.hashCommand false in
#print axioms BitSparseLiveReserve.archive_value
set_option linter.hashCommand false in
#print axioms BitSparseLiveReserve.reserved_price
