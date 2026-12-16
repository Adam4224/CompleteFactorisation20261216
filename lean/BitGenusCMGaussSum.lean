module

public import BitGenusCMRiemann

@[expose] public section

/-! The Gauss sum of a semicharacter and the autocorrelation of its
positive locus. Unimodularity makes every nontrivial correlation zero. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace Periods
variable {M : Type} [AddCommGroup M] (L : Periods M)

open Riemann

def q (ε : Characteristic) (t : Characteristic) := L.χ ε (L.rep t)
def gauss (ε : Characteristic) := ∑ t, L.q ε t

theorem χ_period (ε : Characteristic) (m b : M) :
    L.χ ε (m+(b+b)) = L.χ ε m := by
  rw [L.χ_add,L.χ_twice,← phase_period,map_add,phase_even,mul_one,mul_one]

theorem q_code (ε : Characteristic) (m : M) : L.q ε (L.code m) = L.χ ε m := by
  obtain ⟨b,hb⟩ := L.code_eq.mp (L.code_rep (L.code m))
  rw [q,hb,L.χ_period]

@[simp] theorem q_zero (ε : Characteristic) : L.q ε 0 = 1 := by simp [q,L.χ_zero]

theorem q_sign (ε t : Characteristic) : L.q ε t = 1 ∨ L.q ε t = -1 := by
  unfold q χ sign
  split <;> simp

theorem q_add (ε t u : Characteristic) :
    L.q ε (t+u) = L.q ε t * L.q ε u * phase (L.ι (L.rep t)) (L.ι (L.rep u)) := by
  have e := L.q_code ε (L.rep t+L.rep u)
  rw [map_add,L.code_rep,L.code_rep,L.χ_add,← phase_period] at e
  exact e

theorem q_corr (ε t : Characteristic) :
    ∑ u, L.q ε (t+u) * L.q ε u = if t = 0 then 16 else 0 := by
  have e (u) : L.q ε (t+u) * L.q ε u =
      L.q ε t * phase (L.ι (L.rep t)) (L.ι (L.rep u)) := by
    rw [L.q_add,mul_right_comm,mul_assoc (L.q ε t),show L.q ε u * L.q ε u = 1 from L.χ_sq ε _,mul_one]
  simp_rw [e]
  rw [← Finset.mul_sum,L.sum_phase]
  split <;> simp_all only [q_zero,one_mul,mul_zero]

theorem gauss_sq (ε : Characteristic) : L.gauss ε ^ 2 = 16 := by
  have h : ∑ t, ∑ u, L.q ε (t+u) * L.q ε u = 16 := by simp [L.q_corr]
  rw [Finset.sum_comm] at h
  simp only [← Finset.sum_mul,show ∀ u, ∑ t, L.q ε (t+u) = L.gauss ε from fun u =>
    Equiv.sum_comp (Equiv.addRight u) (L.q ε),← Finset.mul_sum] at h
  rw [sq]
  exact h

def good (ε t : Characteristic) :=
  Finset.univ.filter (fun u => L.q ε u = 1 ∧ L.q ε (t+u) = 1)

theorem good_count (ε t : Characteristic) :
    4 * ((L.good ε t).card : ℂ) = 16 + 2*L.gauss ε + if t = 0 then 16 else 0 := by
  have e (u) : (1 + L.q ε (t+u)) * (1 + L.q ε u) =
      if L.q ε u = 1 ∧ L.q ε (t+u) = 1 then (4:ℂ) else 0 := by
    rcases L.q_sign ε u with h|h <;> rcases L.q_sign ε (t+u) with k|k <;> norm_num [h,k]
  have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => e u)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm] at s
  change _ = 4 * ((L.good ε t).card : ℂ) at s
  rw [← s]
  simp only [add_mul,mul_add,one_mul,mul_one,Finset.sum_add_distrib,L.q_corr,
    show ∑ u, L.q ε (t+u) = L.gauss ε from Equiv.sum_comp (Equiv.addLeft t) (L.q ε),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have card : Fintype.card Characteristic = 16 := by simp [Characteristic,ZMod.card]
  rw [card]
  unfold gauss
  push_cast
  ring

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.good_count
