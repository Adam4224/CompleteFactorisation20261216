module

public import BitYRatio

@[expose] public section

/-! Product of denominators. Each factor is evaluated once, and
the product width is at most the sum of the input widths plus one. -/
namespace BitYRatio
open BitXCode BitYFeasible BitYMetadata BitYCost Finset
set_option maxRecDepth 19000
set_option maxHeartbeats 3500000

variable {S : Type} {e : S → T} {w n : S → ℕ} {d : Index n → ℕ}

def extend (d : Index n → ℕ) (s : S) (i : ℕ) := if h : i < n s then d ⟨s,i,h⟩ else 1

def partialD (d : Index n → ℕ) (s : S) (j : ℕ) := ∏ i ∈ range j, extend d s i
def denom (d : Index n → ℕ) (s : S) := partialD d s (n s)

theorem step (d : Index n → ℕ) (s : S) (i : ℕ) (h : i < n s) :
    partialD d s (i+1) = partialD d s i * d ⟨s,i,h⟩ := by
  simp only [partialD,prod_range_succ,extend,dite_eq_left h]

theorem bound (d : Index n → ℕ) (s : S) (b : ℕ)
    (cap : ∀ i : Fin (n s), (d ⟨s,i⟩).size ≤ b) (j : ℕ) (h : j ≤ n s) :
    (partialD d s j).size ≤ j*b+1 := by
  induction j with
  | zero => simp [partialD]
  | succ j ih =>
    rw [step d s j h,Nat.succ_mul]
    apply (BitYArithmetic.size_mul _ _).trans
    have := cap ⟨j,h⟩
    specialize ih (by omega)
    omega

theorem product (len : Num e w n) (dim : Small w n)
    (entries : Num (elemInput e n) (fun u => w u.1) d) :
    Num e w (denom d) := by
  obtain ⟨m,b⟩ := entries.width
  let B := fun s => (w s + 2)^m
  have hb : Small w B := (Small.scale.add (.const 2)).pow _
  apply Num.recursion (x:=partialD d) len dim ((dim.mul hb).add (.const 1))
  · intro s i hi
    exact (bound d s (B s) (fun j => b ⟨s,j⟩) i hi).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _)
  · exact (Num.const 1).eq (by intro s; simp [partialD])
  · intro env idx prev
    have val := entries.bind id (env.pair idx.fast)
    exact (prev.mul val).eq (fun u => (step d u.1 _ u.2.isLt).symm)

theorem divides (d : Index n → ℕ) (s : S) (i : Fin (n s)) :
    d ⟨s,i⟩ ∣ denom d s := by
  have h := Finset.dvd_prod_of_mem (extend d s) (Finset.mem_range.mpr i.isLt)
  rw [show d ⟨s,i⟩ = extend d s i.val by simp [extend,i.isLt]]
  exact h

theorem denom_pos (h : ∀ u, 0 < d u) (s : S) : 0 < denom d s := by
  unfold denom partialD
  apply Finset.prod_pos
  intro i hi
  rw [extend,dite_eq_left (Finset.mem_range.mp hi)]
  exact h _

end BitYRatio
#print axioms BitYRatio.product
