module

public import BitYCarriedInsert

@[expose] public section

/-! Accumulate the carried factors by the emitted right fold. The
width cap holds for every suffix, before and after each insertion. -/
noncomputable section
namespace BitYCarried
open KalaiLocalRootCRT (PrimePower moduli modulus_positive carriedWeight)
open KalaiCarriedFactors (addPrime merge merged_product coefficientFactors coefficient_product)
open KalaiPhysicalFilter (modulus)
open KalaiPrimePowerRoots (weight)
open KalaiDyadicProposal (bandUpper)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
variable {n m k q p W : ℕ} {xs d u v : List ℕ} {f : PrimePower} {fs : List PrimePower}
open BitXCode BitYCost
open BitXCode (index)
open BitYDelayed (delay)
open BitYDelayCost (head closure)
open BitYPre (indexed eq_apply add_apply mul_apply pow_apply)
variable {a b c d' x y z t g r u' e ρ η : T} {i j l : ℕ}

noncomputable def mergeCode := YPrograms.code.KalaiCarriedFactors.merge
noncomputable def mergeStep := YPrograms.code.KalaiCarriedFactors.merge._f
noncomputable def mergeBody := mergeStep.right.right.right
noncomputable def mergeFn (ρ : T) := T.pair mergeStep.right ρ

def mergeCost (W n : ℕ) := n*(addCost W W+400)+240

def MergeRead (g v : T) (i : ℕ) :=
  ∃ a j k, Call g .nil a j ∧ Call a .nil v k ∧ j+k ≤ i

theorem mergePrevious (h : MergeRead (delay BitYDelayed.tail x g η) y i)
    {a b δ : T} {j k : ℕ} (u : Within a δ (delay BitYDelayed.tail x g η) j)
    (v : Within b δ .nil k) :
    Within (.app (.app (.lam (.app .arg (.literal .nil))) a) b) δ y (i+j+k+7) := by
  obtain ⟨_,_,_,p,q,h⟩ := h
  exact (q.run (previous p u) v).mono (by omega)

theorem merge_loop (h : Valid xs) (width : xs.prod.size ≤ W) (ρ η : T) :
    MergeRead (delay BitYDelayed.tail (vec xs) (mergeFn ρ) η) (pack (merge xs h))
      (mergeCost W xs.length) := by
  induction xs with
  | nil =>
    let e := push .nil mergeBody (push .nil mergeBody.lam (push .nil mergeStep.right ρ))
    have w := within_eval% mergeBody at e using []
    have t := head (BitYDelayCost.stop BitYDelayed.tail (mergeFn ρ) η)
      (Call.body Within.lam) (Call.body Within.lam)
    rw [merge]
    exact ⟨_,_,_,t,Call.body w,by unfold mergeCost; simp⟩
  | cons p xs ih =>
    have hp := h p List.mem_cons_self
    have tail : Valid xs := fun q a => h q (List.mem_cons_of_mem p a)
    have small : xs.prod.size ≤ W := (Nat.size_le_size
      (Nat.le_mul_of_pos_left xs.prod hp.pos)).trans width
    let e := push .nil mergeBody (push (delay BitYDelayed.tail (vec xs) (mergeFn ρ) η)
      mergeBody.lam (push (vec (p::xs)) mergeStep.right ρ))
    have w := within_eval% mergeBody at e using
      [insert (merged tail small) p hp,mergePrevious (ih tail small)]
    have t := head (BitYDelayCost.list (num p) (vec xs) (mergeFn ρ) η)
      (Call.body Within.lam) (Call.body Within.lam)
    rw [merge]
    exact ⟨_,_,_,t,Call.body w,by unfold mergeCost; rw [List.length_cons,Nat.succ_mul xs.length]; omega⟩

theorem merged_run (h : Valid xs) (width : xs.prod.size ≤ W)
    (u : Within a ρ (vec xs) i) (v : Within b ρ .nil j) :
    Within (.app (.app mergeCode a) b) ρ (pack (merge xs h)) (i+j+mergeCost W W+40) := by
  let e := push .nil mergeCode.right.right (push (vec xs) mergeCode.right ρ)
  obtain ⟨_,_,_,r,s,le⟩ := merge_loop h width e (closure BitYDelayed.tail (vec xs) e)
  have t := enter r (indexed 1 (x:=vec xs) (ρ:=e) rfl) (Within.lam (p:=mergeStep.right))
  have bound := Nat.mul_le_mul_right (addCost W W+400) (prime_size h width)
  exact (Within.app (.app .lam u .lam) v (s.run t .literal)).mono (by unfold mergeCost at *; omega)

end BitYCarried
#print axioms BitYCarried.merged_run
