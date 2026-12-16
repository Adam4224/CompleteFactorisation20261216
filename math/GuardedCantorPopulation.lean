module

public import GuardedCantorDeletion

@[expose] public section

/-! Astra 6.2. From the selected raw quintic order fibres to the
original guarded recognition block. -/
noncomputable section
namespace GuardedCantorPopulation
open Polynomial GenusTwoCompositeDraw GuardedCantorAffine GuardedCantorSpecialize
open GuardedCantorUsefulTapes GuardedCantorDeletion
open scoped Polynomial Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

variable {p : ℕ} [NeZero p] [Fact p.Prime] [Fact (1<p)]

def orderOf (f : (ZMod p)[X]) : ℕ := Nat.card (Reduced f)

def selectedModels (F : Finset (ZMod p)[X]) (orders exceptions : Finset ℕ) :
    Finset (ZMod p)[X] :=
  F.filter (fun f => orderOf f ∈ orders \ exceptions)

theorem selectedModelCount (F : Finset (ZMod p)[X]) (orders exceptions : Finset ℕ) (C : ℕ)
    (ex : exceptions.card≤p)
    (fibres : ∀ t∈orders \ exceptions, C≤(F.filter (fun f => orderOf f=t)).card) :
    (orders.card-p)*C≤(selectedModels F orders exceptions).card := by
  let S : Finset ℕ := orders \ exceptions
  have e := Finset.card_eq_sum_card_fiberwise (f:=orderOf) (s:=selectedModels F orders exceptions)
    (t:=S) (fun f hf => (Finset.mem_filter.mp hf).2)
  have cardS : orders.card-p≤S.card := by
    have eq := Finset.card_sdiff_add_card_inter orders exceptions
    have b : (orders∩exceptions).card≤exceptions.card :=
      Finset.card_le_card Finset.inter_subset_right
    change S.card+(orders∩exceptions).card=orders.card at eq
    omega
  rw [e]
  calc
    (orders.card-p)*C ≤ S.card*C := Nat.mul_le_mul_right C cardS
    _ = ∑ _t∈S,C := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t ht
      have he : (selectedModels F orders exceptions).filter (fun f => orderOf f=t)=
          F.filter (fun f => orderOf f=t) := by
        ext f
        have hh : t∈orders \ exceptions := ht
        by_cases hf : orderOf f=t <;> simp only [selectedModels,Finset.mem_filter,hf,hh,and_true,and_false]
      rw [he]
      exact fibres t ht

/-- Only the order population is supplied by the published
quintic-fibre theorem and the smooth-order analysis. The finite
deletion, distinct raw model counts, and fair-bit program are exact. -/
theorem recognitionFromOrderFibres {a q : ℕ} [NeZero a] [Fact (1<a)] [NeZero q]
    [Fact q.Prime] [Fact (1<q)] (attach : p*q∣a) (cop : p.Coprime q)
    (large : 8100<p) (z C : ℕ) (odd : IsUnit (2:ZMod p)) (F : Finset (ZMod p)[X])
    (orders exceptions : Finset ℕ) (ex : exceptions.card≤p)
    (fibres : ∀ t∈orders \ exceptions,C≤(F.filter (fun f => orderOf f=t)).card)
    (curve : ∀ f∈F,f.natDegree=5 ∧ Squarefree f)
    (central : ∀ t∈orders,p^2/2≤t ∧ t≤2*p^2)
    (ordersSmooth : ∀ t∈orders,∃ m,t=2*m ∧ Odd m ∧ (∀ l,l.Prime → l∣m → l≤z)) :
    ((((orders.card-p)*C*(p^2/2-(14*p+3))):ℕ):ℝ)/(768*(p:ℝ)^8)≤
      (Nat.card {b : Bits a // inRange b ∧ verifiedSplit (primeStages a z) (fromBits b)}:ℝ)/
        ((2:ℝ)^a.size)^8 := by
  let G := selectedModels F orders exceptions
  have gp : ∀ f∈G,UsefulCurve (p:=p) a z f := by
    intro f h
    have e := Finset.mem_filter.mp h
    have tf := (Finset.mem_sdiff.mp e.2).1
    have tc := central (orderOf f) tf
    let m := Classical.choose (ordersSmooth (orderOf f) tf)
    have ⟨eq,mo,sm⟩ := Classical.choose_spec (ordersSmooth (orderOf f) tf)
    have ap : p≤a := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne a)) ((dvd_mul_right p q).trans attach)
    have pp : p^2≤a^2 := Nat.pow_le_pow_left ap _
    have mcap : m≤16*a^2 := by rw [eq] at tc; omega
    have cap : 6*(14*p+3)≤p^2/2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
      nlinarith [show 200≤p by omega, Nat.mul_le_mul_right p (show 200≤p by omega)]
    exact ⟨m,(curve f e.1).1,(curve f e.1).2,eq,mo,mcap,sm,cap.trans (eq ▸ tc.1)⟩
  have lower : (orders.card-p)*C*(p^2/2-(14*p+3))≤
      ∑ f∈G,(Nat.card (Reduced f)-(14*p+3)) := calc
    _ ≤ G.card*(p^2/2-(14*p+3)) :=
      Nat.mul_le_mul_right _ (selectedModelCount F orders exceptions C ex fibres)
    _ = ∑ _f∈G, (p^2/2-(14*p+3)) := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro f hf
      have ht := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).2).1
      exact Nat.sub_le_sub_right (central _ ht).1 _
  apply le_trans _ (usefulBlockWithoutDeletion attach cop z G odd gp)
  exact div_le_div_of_nonneg_right (by exact_mod_cast lower) (by positivity)

#print axioms selectedModelCount
#print axioms recognitionFromOrderFibres

end GuardedCantorPopulation
