module

public import BitFlagAggregatePrice

@[expose] public section

/-! Astra 6.2. Charge the mounted matrix using only local row bounds
and the count of reached rows. Cancellation cannot increase either the
number of flags or the maximum width of a surviving label. -/
namespace BitFlagArchiveProfile
open NativeMixedLedger NativeObservedArchive NativePrintedExtras
open BitFlagRows BitFlagMountedCall
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem after_cancel {α : Type} (code width : α→ℕ) (xs : List (α×ZMod 2)) (n w : ℕ)
    (size : xs.length≤n) (room : ∀x∈xs,width x.1≤w) :
    (SparseParityRuns.flags code xs).length≤n ∧ ∀x∈SparseParityRuns.flags code xs,width x≤w := by
  let order := fun p q : α×ZMod 2 => decide (code p.1≤code q.1)
  let sorted := xs.mergeSort order
  let combined := SparseParityRuns.combine code sorted
  constructor
  · change ((combined.filter _).map Prod.fst).length≤n
    rw [List.length_map]
    have short : combined.length≤sorted.length := BitMountParity.combined_length code sorted
    exact (List.length_filter_le _ _).trans (short.trans ((List.length_mergeSort _).le.trans size))
  · intro x mem
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem
    have inside := SparseParityRuns.combined_keys code (List.mem_filter.mp h).1
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp inside
    apply eq ▸ room q
    exact (List.mergeSort_perm _ _).mem_iff.mp hq

def RowRoom {N s : ℕ} (A : ℕ) (F : Family N s) (j : FieldSlot s)
    (rs : PrivateWordProduct.Records) (priv : Bool) (n w t : ℕ) : Prop :=
  let emit := BitFlagEmission.emit A F j rs priv
  emit.2≤t ∧ emit.1.length≤n ∧ ∀x∈emit.1,BitArchiveKeys.width F.probeCount x.1≤w

theorem output_room {N s : ℕ} (A : ℕ) (F : Family N s) (j : FieldSlot s)
    (rs : PrivateWordProduct.Records) (priv : Bool) (n w t : ℕ) (tags : 3≤w)
    (h : RowRoom A F j rs priv n w t) :
    (row A F j rs priv).2≤BitFlagAggregatePrice.rowCap A n w t ∧
    (row A F j rs priv).1.length≤n ∧ ∀x∈(row A F j rs priv).1,BitArchiveKeys.width F.probeCount x≤w := by
  refine ⟨BitFlagAggregatePrice.row_bound A F j rs priv n w t tags h.1 h.2.1 h.2.2,?_⟩
  rw [row_value,←BitFlagEmission.emit_value A]
  exact after_cancel _ _ _ _ _ h.2.1 h.2.2

theorem cells_eq {α : Type} (xs : List (List α)) : cells xs=xs.length+xs.flatten.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [cells,List.map_cons,List.sum_cons,List.length_cons,List.flatten_cons,List.length_append] at ih ⊢
    omega

def budget (A m n w t : ℕ) :=
  let e := m+m*n
  (A+1)*(m*(BitFlagAggregatePrice.rowCap A n w t+7)+5)+
   (4096*(51+1)*(e+1+1)^2+12*(e+1))*BitMountKeyCode.unit (16*w+A+e.size+4)

theorem actual {N raw s : ℕ} (A : ℕ) (F : Family N s) (rows : NativePhysicalPrepared.Returned raw)
    (pivots : PivotRows s) (m n w t : ℕ) (tags : 3≤w) (num : rows.length+pivots.length≤m)
    (pr : ∀x∈rows,RowRoom A F none x.2 true n w t)
    (pv : ∀x∈pivots,RowRoom A F (some x.2.1) [(x.1,x.2.2)] false n w t) :
    (build A F rows pivots).2≤budget A m n w t := by
  let rs := flags A F rows pivots
  have hp x h := output_room A F _ _ _ n w t tags (pr x h)
  have hv x h := output_room A F _ _ _ n w t tags (pv x h)
  have fee := BitFlagAggregatePrice.all_rows A F rows pivots _ (fun x h=>(hp x h).1) (fun x h=>(hv x h).1)
  have eq : rs.1=rows.map (fun x=>(row A F none x.2 true).1) ++
      pivots.map (fun x=>(row A F (some x.2.1) [(x.1,x.2.2)] false).1) := by
    simp only [rs,flags,(BitSparsePaidScan.append _ _).agrees,rowMap_value]
  have total : rs.1.length≤m := by simpa only [eq,List.length_append,List.length_map] using num
  have profile (xs) (abs : xs∈rs.1) : xs.length≤n ∧ ∀x∈xs,BitArchiveKeys.width F.probeCount x≤w := by
    rw [eq,List.mem_append] at abs
    rcases abs with h|h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h; exact (hp y hy).2
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h; exact (hv y hy).2
  have joined : rs.1.flatten.length≤m*n := by
    rw [List.length_flatten]
    exact (BitFlagLists.sum_bound rs.1 (f:=List.length) (fun x h=>(profile x h).1)).trans (Nat.mul_le_mul_right _ total)
  have e := Nat.add_le_add total joined
  have ec : cells rs.1≤m+m*n := (cells_eq _).le.trans e
  have width := largest_le _ rs.1 w tags (fun xs h=>largest_le _ xs w tags (profile xs h).2)
  change largest (largest (BitArchiveKeys.width F.probeCount)) rs.1≤w at width
  have unitbound : tariff A F rs.1≤BitMountKeyCode.unit (16*w+A+(m+m*n).size+4) :=
    BitMountKeyCode.monotone_unit (by have ec' := Nat.size_le_size ec; omega)
  apply (BitFlagMountPrice.actual A F rows pivots).trans
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (fee.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ num) 5))
  · apply Nat.mul_le_mul _ unitbound
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.succ_le_succ e)) 2))
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ ec))

end BitFlagArchiveProfile
set_option linter.hashCommand false in
#print axioms BitFlagArchiveProfile.actual
