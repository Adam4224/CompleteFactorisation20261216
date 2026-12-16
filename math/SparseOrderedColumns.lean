module

public import SparsePrintedIteration
public import Mathlib.Data.List.Destutter
public import Mathlib.Data.List.Sort

@[expose] public section

/-! Astra 6.2. Compact the actual encountered column keys, then
find their indices by bounded binary search on a materialized
increasing code array. -/
noncomputable section
namespace SparseOrderedColumns
open scoped Classical
set_option maxHeartbeats 1800000

section Columns
variable {Key : Type*} (code : Key → ℕ)

def ordered (keys : List Key) : List Key :=
  (keys.mergeSort (fun a b=>code a≤code b)).destutter (fun a b=>code a<code b)

private theorem mem_tail (inj : Function.Injective code) (a p : Key) (xs : List Key)
    (sorted : List.Pairwise (fun a b=>code a≤code b) (a::xs)) :
    p∈xs.destutter' (fun a b=>code a<code b) a ↔ p∈a::xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b t ih =>
    have weak := (List.pairwise_cons.mp sorted).1 b List.mem_cons_self
    have tail := (List.pairwise_cons.mp sorted).2
    by_cases strict : code a<code b
    · simp only [List.destutter'_cons_pos (R:=fun a b : Key=>code a<code b) t strict,List.mem_cons,ih b tail]
    · have eq : a=b := inj (Nat.le_antisymm weak (Nat.le_of_not_gt strict))
      subst b
      simp only [List.destutter'_cons_neg (R:=fun a b : Key=>code a<code b) t (Nat.lt_irrefl _),List.mem_cons,ih a tail]
      tauto

private theorem mem_after (inj : Function.Injective code) (key : Key) (keys : List Key)
    (sorted : List.Pairwise (fun a b=>code a≤code b) keys) :
    key∈keys.destutter (fun a b=>code a<code b) ↔ key∈keys := by
  cases keys with
  | nil => rfl
  | cons a tail => exact mem_tail code inj a key tail sorted

theorem mem_ordered (inj : Function.Injective code) (keys : List Key) (key : Key) :
    key∈ordered code keys ↔ key∈keys := by
  letI : Std.Total (fun a b=>code a≤code b) := ⟨fun a b=>le_total (code a) (code b)⟩
  letI : IsTrans Key (fun a b=>code a≤code b) := ⟨fun _ _ _ h h'=>h.trans h'⟩
  unfold ordered
  rw [mem_after code inj key _ (List.pairwise_mergeSort' _ _), (List.mergeSort_perm _ _).mem_iff]

theorem sorted_ordered (keys : List Key) :
    (ordered code keys).Pairwise (fun a b=>code a<code b) := by
  letI : IsTrans Key (fun a b=>code a<code b) := ⟨fun _ _ _ h h' => h.trans h'⟩
  exact List.isChain_iff_pairwise.mp (List.isChain_destutter (fun a b=>code a<code b) _)

theorem nodup_ordered (keys : List Key) : (ordered code keys).Nodup := by
  apply (sorted_ordered code keys).imp
  intro a b h eq
  subst b
  exact Nat.lt_irrefl _ h

theorem ordered_strict (keys : List Key) :
    StrictMono (fun i : Fin (ordered code keys).length=>code ((ordered code keys).get i)) := by
  intro i j lt
  exact (List.pairwise_iff_get.mp (sorted_ordered code keys)) i j lt

end Columns

section Lookup
variable {n : ℕ}

def find (code : Fin n→ℕ) (goal : ℕ) : ℕ→ℕ→ℕ→Option (Fin n)
  | 0,_,_ => none
  | fuel+1,lo,hi =>
    if h : lo<hi ∧ hi≤n then
      let mid : Fin n := ⟨lo+(hi-lo)/2,by omega⟩
      if code mid=goal then some mid
      else if code mid<goal then find code goal fuel (mid.val+1) hi
      else find code goal fuel lo mid.val
    else none

theorem find_sound (code : Fin n→ℕ) (goal fuel lo hi : ℕ) (j : Fin n)
    (hit : find code goal fuel lo hi=some j) : code j=goal := by
  induction fuel generalizing lo hi with
  | zero => simp [find] at hit
  | succ fuel ih =>
    unfold find at hit
    split at hit
    · rename_i span
      dsimp only at hit
      split at hit
      · rename_i same
        have eq := Option.some.inj hit
        rw [←eq]
        exact same
      · split at hit <;> exact ih _ _ hit
    · contradiction

theorem find_complete (code : Fin n→ℕ) (sorted : StrictMono code) (j : Fin n)
    (fuel lo hi : ℕ) (lower : lo≤j.val) (upper : j.val<hi) (bound : hi≤n)
    (enough : hi-lo<2^fuel) :
    find code (code j) fuel lo hi=some j := by
  induction fuel generalizing lo hi with
  | zero => simp only [pow_zero] at enough; omega
  | succ fuel ih =>
    have span : lo<hi ∧ hi≤n := ⟨lower.trans_lt upper,bound⟩
    let mid : Fin n := ⟨lo+(hi-lo)/2,by omega⟩
    have changeFind :
        find code (code j) (fuel+1) lo hi =
          if code mid=code j then some mid else
            if code mid<code j then find code (code j) fuel (mid.val+1) hi
            else find code (code j) fuel lo mid.val := by
      simp only [find,dif_pos span,mid]
    rw [changeFind]
    by_cases equal : code mid=code j
    · rw [if_pos equal,sorted.injective equal]
    · rw [if_neg equal]
      by_cases left : code mid<code j
      · rw [if_pos left]
        have order : mid<j := by
          by_contra h
          exact (not_lt_of_ge (sorted.monotone (le_of_not_gt h))) left
        have le : mid.val+1≤j.val := order
        apply ih _ _ le upper bound
        rw [pow_succ] at enough
        dsimp only [mid]
        omega
      · rw [if_neg left]
        have right : code j<code mid := lt_of_le_of_ne (le_of_not_gt left) (Ne.symm equal)
        have order : j<mid := by
          by_contra h
          exact (not_lt_of_ge (sorted.monotone (le_of_not_gt h))) right
        have lt : j.val<mid.val := order
        apply ih _ _ lower lt (mid.isLt.le)
        rw [pow_succ] at enough
        dsimp only [mid]
        omega

def lookup (code : Fin n→ℕ) (key : ℕ) : Option (Fin n) :=
  find code key (Nat.clog 2 (n+1)) 0 n

theorem lookup_sound (code : Fin n→ℕ) (key : ℕ) {i : Fin n}
    (h : lookup code key=some i) : code i=key :=
  find_sound code key _ _ _ i h

theorem lookup_exact (code : Fin n→ℕ) (strictly : StrictMono code) (i : Fin n) :
    lookup code (code i)=some i := by
  unfold lookup
  apply find_complete code strictly i _ 0 n (Nat.zero_le _) i.isLt le_rfl
  rw [Nat.sub_zero]
  exact (Nat.lt_succ_self n).trans_le (Nat.le_pow_clog (by decide) _)

end Lookup
end SparseOrderedColumns
