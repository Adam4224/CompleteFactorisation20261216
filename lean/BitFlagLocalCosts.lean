module

public import BitFlagLists
public import BitFlagAtom

@[expose] public section

/-! Astra 6.2. Bound each row traversal by the actual child sizes. -/
namespace BitFlagLocalCosts
open BitSparsePaidFold BitFlagLists
set_option autoImplicit false

theorem mapped {α β : Type} {f : α→β} {price : α→ℕ} (get : (x:α)→Paid (f x) (price x))
    (xs : List α) (n t : ℕ) (size : xs.length≤n) (room : ∀x∈xs,price x≤t) :
    (gather get xs).work≤n*(t+4)+1 := by
  have b : sumPrice (fun x=>price x+4) xs≤xs.length*(t+4) :=
    sum_bound xs (fun x h=>Nat.add_le_add_right (room x h) 4)
  exact (gather get xs).fits.trans (Nat.add_le_add_right (b.trans (Nat.mul_le_mul_right _ size)) 1)

theorem flattened {α β : Type} {f : α→List β} {price : α→ℕ} (get : (x:α)→Paid (f x) (price x))
    (xs : List α) (n m t : ℕ) (size : xs.length≤n) (lengths : ∀x∈xs,(f x).length≤m)
    (room : ∀x∈xs,price x≤t) : (flatten get xs).work≤n*(t+3*(m+1)+4)+1 := by
  have b : sumPrice (fun x=>price x+3*((f x).length+1)+4) xs≤xs.length*(t+3*(m+1)+4) := by
    apply sum_bound; intro x h
    have hp := room x h; have hl := lengths x h; omega
  exact (flatten get xs).fits.trans (Nat.add_le_add_right (b.trans (Nat.mul_le_mul_right _ size)) 1)

theorem join_length {α β : Type} (f : α→List β) (xs : List α) (n m : ℕ)
    (size : xs.length≤n) (lengths : ∀x∈xs,(f x).length≤m) : (xs.map f).flatten.length≤n*m := by
  rw [List.length_flatten,List.map_map]
  exact (sum_bound xs (f:=fun x=>(f x).length) lengths).trans (Nat.mul_le_mul_right _ size)

theorem flatten_live {α β : Type} {f : α→List β} {price : α→ℕ} (get : (x:α)→Paid (f x) (price x))
    (xs : List α) (m t : ℕ) (lengths : ∀x∈xs,(f x).length≤m) (room : ∀x∈xs,(get x).work≤t) :
    (flatten get xs).work≤xs.length*(t+3*(m+1)+4)+1 := by
  induction xs with
  | nil => simpa [sumPrice] using (flatten get []).fits
  | cons x tl ih =>
    let head := get x
    let tail := flatten get tl
    let out := BitSparsePaidScan.append head.value tail.value
    have h : head.work≤t := room x (List.mem_cons_self)
    have l : head.value.length≤m := (congrArg List.length head.agrees).le.trans (lengths x (List.mem_cons_self))
    have rest : tail.work≤tl.length*(t+3*(m+1)+4)+1 := ih
      (fun y hy=>lengths y (List.mem_cons_of_mem _ hy)) (fun y hy=>room y (List.mem_cons_of_mem _ hy))
    have append := out.fits
    change head.work+tail.work+out.work+4≤(tl.length+1)*(t+3*(m+1)+4)+1
    nlinarith only [h,l,rest,append]

theorem bit_word_mono {A B w t : ℕ} (a : A≤B) (b : w≤t) : BitFlagAtom.wordBill A w≤BitFlagAtom.wordBill B t := by
  unfold BitFlagAtom.wordBill; gcongr

theorem bit_inverse_mono {A B w t : ℕ} (a : A≤B) (b : w≤t) : BitFlagAtom.inverseBill A w≤BitFlagAtom.inverseBill B t := by
  unfold BitFlagAtom.inverseBill; gcongr

theorem bit_power_mono {A B w t : ℕ} (a : A≤B) (b : w≤t) : BitFlagAtom.powerBill A w≤BitFlagAtom.powerBill B t := by
  unfold BitFlagAtom.powerBill; gcongr

theorem mul_bill {A w : ℕ} (x y : ℤ) (hx : x.natAbs.size≤w) (hy : y.natAbs.size≤w) :
    BitPublicOrderClock.mulTicks A x y≤16*(A+1)*(w+2)*(w+2) := by
  unfold BitPublicOrderClock.mulTicks BitPublicOrderClock.width
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

end BitFlagLocalCosts
set_option linter.hashCommand false in
#print axioms BitFlagLocalCosts.flattened
