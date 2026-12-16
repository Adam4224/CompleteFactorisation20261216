module

public import BitGenusCMGaussSum
public import BitGenusCMMaximum

@[expose] public section

/-! A symmetric section nonzero at the origin has even characteristic.
This follows directly from the four-variable identity on half-periods. -/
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

def evenFn : Prop := ∀ z, f.unitary (-z) = f.unitary z

theorem half_sign (he : f.evenFn) (m : M) (h : f.unitary (half (L.ι m)) ≠ 0) :
    L.χ ε m = 1 := by
  have e := f.unitary_period (-half (L.ι m)) m
  rw [show -half (L.ι m) + L.ι m = half (L.ι m) from
    neg_add_eq_iff_eq_add.mpr (twice_half _).symm,
    phase_neg',show phase (L.ι m) (half (L.ι m)) = 1 by
      rw [phase_formula,half,inner_smul_left,inner_smul_right,map_inv₀,map_ofNat,sub_self,
        mul_zero,Complex.exp_zero],inv_one,mul_one,he _] at e
  exact mul_right_cancel₀ h (e.symm.trans (one_mul _).symm)

def pair (v : V) : Four := ![0,0,v,-v]

theorem P_pair (v : V) : P f (pair v) =
    f.unitary 0 * f.unitary 0 * f.unitary v * f.unitary (-v) := by
  rw [P,Fin.prod_univ_four]
  simp only [pair]
  rfl

theorem T_pair (v : V) (m : M) : T f (pair v) m =
    f.unitary (half (L.ι m)) * f.unitary (half (L.ι m)) *
      f.unitary (v + half (L.ι m)) * f.unitary (-v + half (L.ι m)) := by
  have e : s (pair v) = 0 := by simp [s,pair,Fin.sum_univ_four]
  simp only [T,P,Fin.prod_univ_four,r,e,phase_zero',one_mul,sub_zero]
  rw [show pair v 0 = 0 from rfl,show pair v 1 = 0 from rfl,zero_add]
  rfl

theorem T_pair_zero (v : V) : T f (pair v) (L.rep 0) = P f (pair v) := by
  simp [f.T_pair,f.P_pair]

theorem half_other (hf : f.val 0 ≠ 0) :
    ∃ t : Characteristic, t ≠ 0 ∧ f.unitary (half (L.ι (L.rep t))) ≠ 0 := by
  obtain ⟨c,hc,add⟩ := addition f hf
  by_contra! none
  have h := add (pair 0)
  rw [G,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (by
    intro t _ ht
    simp [f.T_pair,none t ht]),T_pair_zero] at h
  have ne : P f (pair 0) ≠ 0 := by simp [P_pair,unitary,hf]
  have ce : c = 1 := mul_right_cancel₀ ne (h.symm.trans (one_mul _).symm)
  norm_num [ce] at hc

theorem pair_good (he : f.evenFn) (t u : Characteristic)
    (h : T f (pair (half (L.ι (L.rep t)))) (L.rep u) ≠ 0) : u ∈ L.good ε t := by
  rw [f.T_pair] at h
  have ha := left_ne_zero_of_mul h
  have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
  have h₂ := right_ne_zero_of_mul ha
  rw [← half_add,← map_add] at h₂
  have e := f.half_sign he _ h₂
  rw [← L.q_code,map_add,L.code_rep,L.code_rep] at e
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.half_sign he _ h₁,e⟩

theorem T_pair_self (he : f.evenFn) (m : M) (hm : L.χ ε m = 1) :
    T f (pair (half (L.ι m))) m = P f (pair (half (L.ι m))) := by
  have h := f.unitary_period 0 m
  rw [zero_add,hm,phase_zero',one_mul,one_mul] at h
  rw [T_pair,P_pair,twice_half,h,neg_add_cancel,he _]
  ring

end Section
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Section.pair_good
