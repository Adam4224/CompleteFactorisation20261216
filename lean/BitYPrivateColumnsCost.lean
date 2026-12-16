module

public import BitYPrivateColumns

@[expose] public section

/-! A common binary width for the metadata bounds both the per-slot
addition and the running column total. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYPre
open BitYArithmetic (size_add size_mul)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open scoped BigOperators

theorem column_entry_width {fixed W : ℕ} {p : ProbeNumbers}
    (f : fixed.size≤W) (b : p.bad.natAbs.size≤W) (c : p.count.size≤W) :
    columnPartPrice fixed p≤300*(W+1) ∧ (columnValue fixed p).size≤W+2 := by
  have addWidth := (size_add fixed p.count).trans (Nat.add_le_add_right (max_le f c) 1)
  have absWidth := (size_self p.bad.natAbs.size).trans b
  have resultWidth := size_add (fixed+p.count) p.bad.natAbs.size
  unfold columnPartPrice columnValue
  omega

theorem column_prefix_width {s fixed W : ℕ} (a : FieldSlot s → ProbeNumbers)
    (entry : ∀ i, (columnValue fixed (a i)).size≤W+2) (j : ℕ) :
    (columnPrefix fixed a j).size≤j.size+W+3 := by
  have total : columnPrefix fixed a j≤j*2^(W+2) := by
    unfold columnPrefix
    calc
      _ ≤ ∑ _i ∈ Finset.range j, 2^(W+2) := Finset.sum_le_sum (fun i _ =>
        (Nat.lt_size_self (columnValue fixed (tableAt a i))).le.trans (by
          apply Nat.pow_le_pow_right (by decide)
          unfold tableAt
          split <;> apply entry))
      _ = _ := by simp
  have cap := (Nat.size_le_size total).trans (size_mul j (2^(W+2)))
  rw [Nat.size_pow] at cap
  omega

theorem columns_counted_width (k N n m : ℕ) (a : FieldSlot N.size → ProbeNumbers) (table ρ : T) (fee W : ℕ)
    (call : ColumnReads a table fee)
    (fixed : (columnFixed m (2^BitPrivateNumberSchedule.baseBits k N)).size≤W)
    (bits : ∀ i, (a i).bad.natAbs.size≤W ∧ (a i).count.size≤W) :
    Within columnsBody (columnsEnv k N n m table ρ) (num (BitPrivateInitializedSlot.columns k N n m a))
      (columnsPrice k N n m a fee (300*(W+1)) (N.size.size+W+3)) := by
  let F := columnFixed m (2^BitPrivateNumberSchedule.baseBits k N)
  have entry (i : FieldSlot N.size) := column_entry_width (p := a i) fixed (bits i).1 (bits i).2
  apply columns_counted k N n m a table ρ fee (300*(W+1)) (N.size.size+W+3) call
  · intro i
    exact ⟨(entry i).1,(entry i).2.trans (by omega)⟩
  · intro j fit
    have cap := column_prefix_width (fixed := F) (W := W) a (fun i => (entry i).2) j
    have width := Nat.size_le_size fit
    change (columnPrefix F a j).size≤_
    omega

end BitYPrivate
