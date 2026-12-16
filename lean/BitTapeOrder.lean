module

public import BitTapeRecord

@[expose] public section

/-! Stable least-significant-bit radix sorting with arbitrary payloads.
The invariant before all bits have been read is ordering modulo a power of two.
Each pass preserves the entire subsequence for every single key. -/
namespace BitTape
variable {V : Type} {xs ys : List (ℕ × V)} {w : ℕ}

theorem bucket_perm (d : ℕ) (xs : List (ℕ × V)) : (bucket d xs).Perm xs :=
  List.perm_append_comm.trans (List.filter_append_perm (fun x : ℕ × V => x.1.testBit d) xs)

@[simp] theorem length_bucket (d : ℕ) (xs : List (ℕ × V)) :
    (bucket d xs).length = xs.length := (bucket_perm d xs).length_eq

theorem radix_perm (w : ℕ) (xs : List (ℕ × V)) : (radix w xs).Perm xs := by
  induction w with
  | zero => exact .refl _
  | succ w ih => exact (bucket_perm w _).trans ih

@[simp] theorem length_radix (w : ℕ) (xs : List (ℕ × V)) :
    (radix w xs).length = xs.length := (radix_perm w xs).length_eq

theorem bucket_filter (d k : ℕ) (xs : List (ℕ × V)) :
    (bucket d xs).filter (fun p => p.1 == k) = xs.filter (fun p => p.1 == k) := by
  unfold bucket
  rw [List.filter_append]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x.1 = k
    · cases h : k.testBit d with
      | false => simp [-List.filter_filter, e, h, ih]
      | true =>
        have empty : (xs.filter (fun x=> !x.1.testBit d)).filter (fun p=>p.1 == k) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha hk
          have m := (List.mem_filter.mp ha).2
          simp [beq_iff_eq.mp hk,h] at m
        rw [empty,List.nil_append] at ih
        simp [-List.filter_filter,e,h,empty,ih]
    · cases h : x.1.testBit d <;> simp [-List.filter_filter,e,h,ih]

theorem radix_filter (w k : ℕ) (xs : List (ℕ × V)) :
    (radix w xs).filter (fun p => p.1 == k) = xs.filter (fun p => p.1 == k) := by
  induction w with
  | zero => rfl
  | succ w ih => rw [radix,bucket_filter,ih]

private theorem residue (d x : ℕ) :
    x % 2^(d+1) = x % 2^d + (if x.testBit d then 2^d else 0) := by
  let r := x % 2^(d+1)
  have lt : r < 2^(d+1) := Nat.mod_lt x (Nat.two_pow_pos _)
  have test : r.testBit d = x.testBit d := by simp [r]
  have rem : r % 2^d = x % 2^d := by
    unfold r
    rw [pow_succ,Nat.mod_mul_right_mod]
  change r = _
  rw [←test,←rem]
  by_cases small : r < 2^d
  · simp [Nat.testBit_lt_two_pow small,Nat.mod_eq_of_lt small]
  · have big := Nat.le_of_not_gt small
    rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt big lt, ite_eq_left rfl, Nat.mod_eq_sub_mod big]
    rw [pow_succ] at lt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem radix_pairwise_mod (w : ℕ) (xs : List (ℕ × V)) :
    (radix w xs).Pairwise (fun a b => a.1 % 2^w ≤ b.1 % 2^w) := by
  induction w with
  | zero => exact List.pairwise_of_forall fun _ _ => by simp [Nat.mod_one]
  | succ d ih =>
    rw [radix, bucket, List.pairwise_append]
    refine ⟨(ih.filter _).imp_of_mem ?_,(ih.filter _).imp_of_mem ?_,?_⟩
    · intro a b ha hb h
      have p := (List.mem_filter.mp ha).2
      have q := (List.mem_filter.mp hb).2
      simp at p q
      rw [residue d, residue d b.1,p,q]; exact Nat.add_le_add_right h _
    · intro a b ha hb h
      have p := (List.mem_filter.mp ha).2
      have q := (List.mem_filter.mp hb).2
      rw [residue d, residue d b.1,p,q]
      exact Nat.add_le_add_right h _
    · intro a ha b hb
      have p := (List.mem_filter.mp ha).2
      have q := (List.mem_filter.mp hb).2
      simp at p
      rw [residue d, residue d b.1,p,q]
      simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]
      have := Nat.mod_lt a.1 (Nat.two_pow_pos _ : 0 < 2^d)
      omega

theorem radix_pairwise (fit : ∀ x∈xs, x.1 < 2^w) :
    (radix w xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  apply (radix_pairwise_mod w xs).imp_of_mem
  intro a b ha hb h
  have sub := (radix_perm w xs).subset
  rwa [Nat.mod_eq_of_lt (fit a (sub ha)),Nat.mod_eq_of_lt (fit b (sub hb))] at h


private def keyLE (x y : ℕ × V) := decide (x.1 ≤ y.1)

private theorem key_trans (a b c : ℕ × V) : keyLE a b → keyLE b c → keyLE a c := by
  simp only [keyLE, decide_eq_true_eq]
  exact Nat.le_trans

private theorem key_total (a b : ℕ × V) : keyLE a b || keyLE b a := by
  simp [keyLE, Nat.le_total]

private theorem sorted_fiber (k : ℕ) (xs : List (ℕ × V)) :
    (xs.mergeSort keyLE).filter (fun p => p.1 == k) = xs.filter (fun p => p.1 == k) := by
  let p := fun a : ℕ × V => a.1 == k
  have ord : (xs.filter p).Pairwise (fun a b=>keyLE a b) := by
    apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    have ea := (List.mem_filter.mp ha).2
    have eb := (List.mem_filter.mp hb).2
    simp only [p,beq_iff_eq] at ea eb
    simp [keyLE, ea, eb]
  have sub := (List.sublist_mergeSort key_trans key_total ord List.filter_sublist).filter p
  rw [List.filter_eq_self.mpr (fun a h=>(List.mem_filter.mp h).2)] at sub
  exact (sub.eq_of_length ((List.mergeSort_perm xs keyLE).filter p).length_eq.symm).symm

private theorem le_of_head {x y : ℕ × V} (h : (x::xs).Pairwise (fun a b=>a.1 ≤ b.1))
    (mem : y ∈ x::xs) : x.1 ≤ y.1 := by
  rcases List.mem_cons.mp mem with e|m
  · rw [e]
  · exact (List.pairwise_cons.mp h).1 _ m

theorem eq_of_sorted_fibers (perm : xs.Perm ys)
    (hx : xs.Pairwise (fun a b=>a.1 ≤ b.1)) (hy : ys.Pairwise (fun a b=>a.1 ≤ b.1))
    (stable : ∀ k : ℕ, xs.filter (fun p=>p.1 == k) = ys.filter (fun p=>p.1 == k)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using perm.length_eq.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at perm
    | cons y ys =>
      have least := le_of_head hx (perm.symm.subset (List.mem_cons_self (a:=y) (l:=ys)))
      have greatest := le_of_head hy (perm.subset (List.mem_cons_self (a:=x) (l:=xs)))
      have e := Nat.le_antisymm least greatest
      have same : x = y := by
        have s := stable y.1
        simp [e] at s
        exact s.1
      subst y
      congr 1
      apply ih perm.cons_inv (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2
      intro k
      have s := stable k
      by_cases h : x.1 = k <;> simpa [h] using s

theorem radix_eq_mergeSort (fit : ∀ x∈xs, x.1 < 2^w) :
    radix w xs = xs.mergeSort (fun a b=>decide (a.1≤b.1)) := by
  apply eq_of_sorted_fibers ((radix_perm w xs).trans (List.mergeSort_perm xs keyLE).symm)
    (radix_pairwise fit)
  · simpa only [keyLE,decide_eq_true_eq] using List.pairwise_mergeSort key_trans key_total xs
  · intro k
    exact (radix_filter w k xs).trans (sorted_fiber k xs).symm

end BitTape
#print axioms BitTape.radix_eq_mergeSort
