module

public import BitTapeOrder
public import BitSparseIndexed

@[expose] public section

/-! The tape alphabet for the coordinates of the binary extension field.
Index zero is first, including for the all-zero payload used to seed empty rows.
Changing the representation of values commutes with both the sort and the join. -/
namespace BitTape.Sparse

open SparseRecoveryCodec (Code)
open SparseSequentialJoin (merge)
variable {k : ℕ} {V : Type}

def encode (v : Code k) : List Bool := List.ofFn fun i => decide (v i ≠ 0)

@[simp] theorem length_encode (v : Code k) : (encode v).length = k := List.length_ofFn

@[simp] theorem encode_zero (k : ℕ) : encode (0 : Code k) = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, ←ih]
    unfold encode
    rw [List.ofFn_succ]
    rfl

private theorem coefficient_add (a b : ZMod 2) :
    decide (a+b ≠ 0) = Bool.xor (decide (a ≠ 0)) (decide (b ≠ 0)) := by
  revert a b
  decide

theorem encode_add (a b : Code k) :
    encode (a+b) = List.zipWith Bool.xor (encode a) (encode b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold encode
    rw [List.ofFn_succ,List.ofFn_succ (f:=fun i=>decide (a i ≠ 0)),
      List.ofFn_succ (f:=fun i=>decide (b i ≠ 0)),List.zipWith_cons_cons]
    exact congrArg₂ List.cons (coefficient_add (a 0) (b 0))
      (ih (fun i=>a i.succ) (fun i=>b i.succ))

theorem encode_injective : Function.Injective (encode (k:=k)) := by
  intro a b e
  funext i
  have h := congrArg (fun bs : List Bool=>bs[i.val]?) e
  simp only [encode,List.getElem?_ofFn,i.isLt,↓reduceDIte,Option.some.injEq] at h
  have fact (x y : ZMod 2) : decide (x ≠ 0) = decide (y ≠ 0) → x = y := by
    revert x y
    decide
  exact fact _ _ h

def payloads (f : V → List Bool) (xs : List (ℕ × V)) : List Row :=
  xs.map (fun x => (x.1,f x.2))

@[simp] theorem length_payloads (f : V → List Bool) (xs : List (ℕ × V)) :
    (payloads f xs).length = xs.length := List.length_map _

theorem payloads_append (f : V → List Bool) (xs ys : List (ℕ × V)) :
    payloads f (xs ++ ys) = payloads f xs ++ payloads f ys := List.map_append

theorem payloads_radix (f : V → List Bool) (w : ℕ) (xs : List (ℕ × V)) :
    payloads f (radix w xs) = radix w (payloads f xs) := by
  induction w with
  | zero => rfl
  | succ d ih =>
    rw [radix,radix,←ih]
    simp only [bucket,payloads,List.map_append,List.filter_map,Function.comp_def]

theorem payloads_merge (f : V → List Bool) (fuel : ℕ) (es : List (ℕ × ℕ)) (xs : List (ℕ × V)) :
    payloads f (merge fuel es xs) = merge fuel es (payloads f xs) := by
  induction fuel generalizing es xs with
  | zero => rfl
  | succ fuel ih =>
    cases es with
    | nil => rfl
    | cons e es =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        change payloads f (merge (fuel+1) (e::es) (x::xs)) =
          merge (fuel+1) (e::es) ((x.1,f x.2)::payloads f xs)
        rw [merge,merge]
        by_cases he : e.1 < x.1
        · simp only [he,ite_true]
          exact ih es (x::xs)
        by_cases hx : x.1 < e.1
        · simpa only [he,hx,ite_true,ite_false] using ih (e::es) xs
        simp only [he,hx,ite_false]
        exact congrArg (List.cons (e.2, f x.2)) (ih es (x::xs))

end BitTape.Sparse
#print axioms BitTape.Sparse.encode_add
#print axioms BitTape.Sparse.payloads_merge
