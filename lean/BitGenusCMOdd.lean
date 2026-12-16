module

public import BitGenusCMParity

@[expose] public section

/-! The six odd half-periods form a (16,6,2) difference set. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

namespace Section
variable (f : L.Section ε)

theorem gauss_four (he : f.evenFn) (hf : f.val 0 ≠ 0) : L.gauss ε = 4 := by
  obtain ⟨t,ht,nz⟩ := f.half_other hf
  have eq : L.q ε t = 1 := f.half_sign he _ nz
  have e : t + t = 0 := by
    funext i
    simp only [Pi.add_apply,Pi.zero_apply,← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]
  have h : (L.gauss ε - 4)*(L.gauss ε + 4) = 0 := by linear_combination L.gauss_sq ε
  rcases mul_eq_zero.mp h with h|h
  · exact sub_eq_zero.mp h
  have cnt := L.good_count ε t
  simp only [ht,↓reduceIte,eq_neg_of_add_eq_zero_left h] at cnt
  have card : (L.good ε t).card = 2 := by
    have q : ((L.good ε t).card : ℂ) = 2 := by linear_combination cnt / 4
    exact_mod_cast q
  have small : ({t,0} : Finset Characteristic) = L.good ε t := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,good,eq,e]
    · simp [card,ht]
  obtain ⟨c,hc,add⟩ := addition f hf
  let v := half (L.ι (L.rep t))
  have s : G f (pair v) = ∑ u ∈ ({t,0} : Finset Characteristic), T f (pair v) (L.rep u) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro u _ hu
    exact by_contra fun a => hu (small.symm ▸ f.pair_good he t u a)
  rw [Finset.sum_insert (by simpa using ht),Finset.sum_singleton,f.T_pair_zero,
    show T f (pair v) (L.rep t) = P f (pair v) from f.T_pair_self he _ eq,
    add,← two_mul] at s
  have ne : P f (pair v) ≠ 0 := by
    have h₀ : f.unitary 0 ≠ 0 := by simp [unitary,hf]
    rw [P_pair,he _]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₀ h₀) nz) nz
  have ce := mul_right_cancel₀ ne s
  norm_num [ce] at hc

end Section

def oddSet (L : Periods M) (ε : Characteristic) := Finset.univ.filter (fun t => L.q ε t = -1)

theorem mem_odd (t : Characteristic) : t ∈ L.oddSet ε ↔ L.q ε t = -1 := by simp [oddSet]

theorem odd_count (h : L.gauss ε = 4) (t : Characteristic) :
    ((L.oddSet ε).filter (fun u => t+u ∈ L.oddSet ε)).card = if t = 0 then 6 else 2 := by
  have e (u) : (1 - L.q ε (t+u)) * (1 - L.q ε u) =
      if L.q ε u = -1 ∧ L.q ε (t+u) = -1 then (4:ℂ) else 0 := by
    rcases L.q_sign ε u with h|h <;> rcases L.q_sign ε (t+u) with k|k <;> norm_num [h,k]
  have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => e u)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at s
  simp only [sub_mul,mul_sub,one_mul,mul_one,Finset.sum_sub_distrib,L.q_corr,
    show ∑ u, L.q ε (t+u) = L.gauss ε from Equiv.sum_comp (Equiv.addLeft t) (L.q ε),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card Characteristic = 16 by simp [Characteristic,ZMod.card]] at s
  unfold gauss at h
  unfold gauss at s
  rw [h] at s
  simp only [oddSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.filter_filter]
  split <;> rename_i ht <;> simp only [ht,↓reduceIte] at s
  · have e : (↑(Finset.univ.filter (fun u => L.q ε u = -1 ∧ L.q ε (t+u) = -1)).card : ℂ) = 6 := by
      rw [ht]
      push_cast at s
      linear_combination -s/4
    exact_mod_cast e
  · have e : (↑(Finset.univ.filter (fun u => L.q ε u = -1 ∧ L.q ε (t+u) = -1)).card : ℂ) = 2 := by
      push_cast at s
      linear_combination -s/4
    exact_mod_cast e

theorem odd_card (h : L.gauss ε = 4) : (L.oddSet ε).card = 6 := by
  simpa using odd_count h 0

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Section.gauss_four
