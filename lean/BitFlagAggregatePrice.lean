module

public import BitFlagMountPrice
public import BitFlagLocalCosts

@[expose] public section

/-! Astra 6.2. The price of generating all flags is linear in the
number of reached private and pivot rows at a fixed per-row bound. -/
namespace BitFlagAggregatePrice
open BitSparsePaidFold BitFlagRows
open NativeMixedLedger NativeObservedArchive NativePrintedExtras
set_option autoImplicit false
set_option maxHeartbeats 2300000

def sortCap (n : ℕ) := (n+1)*(n+1)*(2*51+2+32)+4*(n+1)+(n*(2*51+12)+1)+(8*n+1)

theorem sort_bound (len n : ℕ) (h : len≤n) : BitMountParity.bill len 51≤sortCap n := by
  have s : len.size≤n := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := len))).trans h
  have m : max 1 len≤n+1 := max_le (by omega) (by omega)
  dsimp only [BitMountParity.bill,BitMountSort.budget,sortCap]; gcongr

def rowCap (A n w t : ℕ) := t+(sortCap n+6*n+3)*BitMountKeyCode.unit (16*w+A+n.size+2)

theorem row_bound {N k : ℕ} (A : ℕ) (F : Family N k) (j : FieldSlot k) (rs : PrivateWordProduct.Records) (priv : Bool)
    (n w t : ℕ) (tags : 3≤w) (op : (BitFlagEmission.emit A F j rs priv).2≤t)
    (len : (BitFlagEmission.emit A F j rs priv).1.length≤n)
    (widths : ∀x∈(BitFlagEmission.emit A F j rs priv).1,BitArchiveKeys.width F.probeCount x.1≤w) :
    (row A F j rs priv).2≤rowCap A n w t := by
  let raw := BitFlagEmission.emit A F j rs priv
  let sort := BitMountParity.flags (BitMountKeyCode.encode F.probeCount) raw.1
  let size := largest (fun z : MatrixKey F×ZMod 2=>BitArchiveKeys.width F.probeCount z.1) raw.1
  have cost : sort.work≤sortCap n := sort.fits.trans (sort_bound raw.1.length n len)
  have bs : size≤w := largest_le _ _ _ tags widths
  have depth := Nat.size_le_size len
  have bit : BitMountKeyCode.unit (16*size+A+raw.1.length.size+2)≤BitMountKeyCode.unit (16*w+A+n.size+2) :=
    BitMountKeyCode.monotone_unit (by change raw.1.length≤n at len; change raw.1.length.size≤n.size at depth; omega)
  exact Nat.add_le_add op (Nat.mul_le_mul (by change sort.work+6*raw.1.length+3≤_; change raw.1.length≤n at len; omega) bit)

theorem all_rows {N raw s : ℕ} (A : ℕ) (F : Family N s) (rows : NativePhysicalPrepared.Returned raw)
    (pivots : PivotRows s) (t : ℕ) (pr : ∀w∈rows,(row A F none w.2 true).2≤t)
    (pv : ∀w∈pivots,(row A F (some w.2.1) [(w.1,w.2.2)] false).2≤t) :
    (flags A F rows pivots).2≤(rows.length+pivots.length)*(t+7)+5 := by
  let a := rowMap (fun w=>row A F none w.2 true) rows
  let b := rowMap (fun w=>row A F (some w.2.1) [(w.1,w.2.2)] false) pivots
  have first : a.2≤rows.length*(t+4)+1 := BitFlagLocalCosts.mapped _ _ _ _ le_rfl pr
  have second : b.2≤pivots.length*(t+4)+1 := BitFlagLocalCosts.mapped _ _ _ _ le_rfl pv
  have count : a.1.length=rows.length := (congrArg List.length (rowMap_value _ rows)).trans (List.length_map _)
  let out := BitSparsePaidScan.append a.1 b.1
  have last : out.work≤3*(rows.length+1) := out.fits.trans_eq (congrArg (fun n=>3*(n+1)) count)
  change a.2+b.2+out.work≤_
  nlinarith only [first,second,last,Nat.zero_le pivots.length]

end BitFlagAggregatePrice
set_option linter.hashCommand false in
#print axioms BitFlagAggregatePrice.all_rows
