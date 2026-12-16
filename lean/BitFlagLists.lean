module

public import BitSparsePaidScan

@[expose] public section

/-! Astra 6.2. Compose row operations without assuming constant-size lists.
The copying charge in a flattening step visits only the left operand. -/
namespace BitFlagLists
open BitSparsePaidFold
set_option autoImplicit false

def sumPrice {α : Type} (price : α→ℕ) (xs : List α) := (xs.map price).sum

def gather {α β : Type} {f : α→β} {price : α→ℕ} (get : (x : α)→Paid (f x) (price x))
    (xs : List α) : Paid (xs.map f) (sumPrice (fun x=>price x+4) xs+1) :=
  match xs with
  | [] => by simpa [sumPrice] using charge ([] : List β) 1
  | x::tl => by
    let head := get x
    let tail := gather get tl
    refine ⟨head.value::tail.value,head.work+tail.work+4,congrArg₂ List.cons head.agrees tail.agrees,?_⟩
    have hh := head.fits; have ht := tail.fits
    simp only [sumPrice,List.map_cons,List.sum_cons] at ht ⊢; omega

def flatten {α β : Type} {f : α→List β} {price : α→ℕ} (get : (x : α)→Paid (f x) (price x))
    (xs : List α) : Paid (xs.map f).flatten (sumPrice (fun x=>price x+3*((f x).length+1)+4) xs+1) :=
  match xs with
  | [] => by simpa [sumPrice] using charge ([] : List β) 1
  | x::tl => by
    let head := get x
    let tail := flatten get tl
    let out := BitSparsePaidScan.append head.value tail.value
    refine ⟨out.value,head.work+tail.work+out.work+4,?_,?_⟩
    · rw [out.agrees,head.agrees,tail.agrees]; rfl
    · have hh := head.fits; have ht := tail.fits
      have ho : out.work≤3*((f x).length+1) := out.fits.trans_eq (congrArg (fun z : List β=>3*(z.length+1)) head.agrees)
      simp only [sumPrice,List.map_cons,List.sum_cons] at ht ⊢; omega

theorem sum_mono {α : Type} (xs : List α) {f g : α→ℕ} (h : ∀x∈xs,f x≤g x) :
    sumPrice f xs≤sumPrice g xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x tl ih =>
    simpa only [sumPrice,List.map_cons,List.sum_cons] using
      Nat.add_le_add (h x (List.mem_cons_self)) (ih fun y hy=>h y (List.mem_cons_of_mem _ hy))

theorem sum_bound {α : Type} (xs : List α) {f : α→ℕ} {v : ℕ} (h : ∀x∈xs,f x≤v) :
    sumPrice f xs≤xs.length*v := by
  induction xs with
  | nil => simp [sumPrice]
  | cons x tl ih =>
    have hx := h x (List.mem_cons_self)
    have ht := ih fun y hy=>h y (List.mem_cons_of_mem _ hy)
    simp only [sumPrice,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

end BitFlagLists
set_option linter.hashCommand false in
#print axioms BitFlagLists.flatten
