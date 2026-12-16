module

public import MainPrivateWindowReciprocal

@[expose] public section

/-! Astra 6.2. The weighted unordered choices in each prime window
supply the factorial needed in the true prefix estimate. -/
noncomputable section
namespace MainPrivateWeightedSubsets
open Finset
open scoped Classical BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

def weightSum {α : Type*} (S : Finset α) (w : α→ℝ) (k : ℕ) : ℝ :=
  ∑ U∈S.powersetCard k,∏ p∈U,w p

private theorem distinguished {α : Type*} (S : Finset α) (w : α→ℝ) (k : ℕ) :
    ((k+1:ℕ):ℝ)*weightSum S w (k+1) = ∑ a∈S,w a*weightSum (S.erase a) w k := by
  classical
  have left :
      ((k+1:ℕ):ℝ)*weightSum S w (k+1) =
        ∑ T∈S.powersetCard (k+1),∑ _a∈T,∏ p∈T,w p := by
    unfold weightSum
    rw [mul_sum]
    apply sum_congr rfl
    intro T h
    simp only [sum_const,nsmul_eq_mul,(mem_powersetCard.mp h).2]
  rw [left,sum_sigma']
  unfold weightSum
  simp_rw [mul_sum]
  rw [sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2,p.1.erase p.2⟩) (fun p _ => ⟨insert p.1 p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h := mem_sigma.mp hp
    have d := mem_powersetCard.mp h.1
    refine mem_sigma.mpr ⟨d.1 h.2,mem_powersetCard.mpr ⟨?_ , by rw [card_erase_of_mem h.2,d.2]; omega⟩⟩
    intro q hq
    exact mem_erase.mpr ⟨(mem_erase.mp hq).1,d.1 (mem_erase.mp hq).2⟩
  · intro p hp
    have h := mem_sigma.mp hp
    have d := mem_powersetCard.mp h.2
    have fresh : p.1∉p.2 := fun e => absurd rfl (mem_erase.mp (d.1 e)).1
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨?_ , by rw [card_insert_of_notMem fresh,d.2]⟩,mem_insert_self ..⟩
    intro q hq
    rcases mem_insert.mp hq with e|m
    · exact e ▸ h.1
    · exact (mem_erase.mp (d.1 m)).2
  · intro ⟨T,a⟩ h
    have hh := (mem_sigma.mp h).2
    exact congrArg (fun V : Finset α => (⟨V,a⟩ : Σ _ : Finset α,α)) (insert_erase hh)
  · intro ⟨a,T⟩ h
    have im := (mem_powersetCard.mp (mem_sigma.mp h).2).1
    have fresh : a∉T := fun e => absurd rfl (mem_erase.mp (im e)).1
    exact congrArg (fun V : Finset α => (⟨a,V⟩ : Σ _ : α,Finset α)) (erase_insert fresh)
  · intro ⟨T,a⟩ h
    exact (mul_prod_erase T w (mem_sigma.mp h).2).symm

theorem weight_mono {α : Type*} {S T : Finset α} (h : S⊆T) (w : α→ℝ)
    (nonneg : ∀ a,0≤w a) (k : ℕ) : weightSum S w k≤weightSum T w k :=
  sum_le_sum_of_subset_of_nonneg (powersetCard_mono h) (fun _ _ _ => prod_nonneg (fun a _ => nonneg a))

theorem factorial_weight {α : Type*} (S : Finset α) (w : α→ℝ) (nonneg : ∀ a,0≤w a) :
    ∀ k,(k.factorial:ℝ)*weightSum S w k≤(∑ a∈S,w a)^k := by
  intro k
  induction k with
  | zero => simp [weightSum]
  | succ k ih =>
    have bound (a : α) : (k.factorial:ℝ)*weightSum (S.erase a) w k≤(∑ a∈S,w a)^k :=
      (mul_le_mul_of_nonneg_left (weight_mono (erase_subset _ _) w nonneg k) (by positivity)).trans ih
    calc
      _ = (k.factorial:ℝ)*(((k+1:ℕ):ℝ)*weightSum S w (k+1)) := by
        rw [Nat.factorial_succ,Nat.cast_mul]
        ring
      _ = (k.factorial:ℝ)*(∑ a∈S,w a*weightSum (S.erase a) w k) := by rw [distinguished]
      _ = ∑ a∈S,w a*((k.factorial:ℝ)*weightSum (S.erase a) w k) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a _
        ring
      _ ≤ ∑ a∈S,w a*(∑ a∈S,w a)^k :=
        sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (bound a) (nonneg a))
      _ = _ := by rw [←sum_mul,pow_succ']

theorem window_weight {N : ℕ} {j : Fin 5}
    (small : (∑ p∈MainPrivateWindowReciprocal.tagPrimes N j,1/(p:ℝ))≤144) :
    weightSum (MainPrivateWindowReciprocal.tagPrimes N j) (fun p => 1/(p:ℝ))
      (MainRoutedSchedule.count N j) ≤
      144^MainRoutedSchedule.count N j/(MainRoutedSchedule.count N j).factorial := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr
  rw [mul_comm]
  exact (factorial_weight _ _ (fun _ => by positivity) _).trans
    (by gcongr)

end MainPrivateWeightedSubsets
