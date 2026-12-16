module

public import BitGenusCMSpace

@[expose] public section

/-! Rational arguments where Kummer coordinates do not vanish simultaneously.
A half-period test is enough, and the resulting locus is a subgroup. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

variable {O : ValuationSubring ℂ}

namespace Normalized
variable (N : L.Normalized O)

def good (x : V) : Prop :=
  x ∈ L.rational ∧ ∃ m, N.value (x + half (L.ι m)) ≠ 0

theorem good_of_value {z : V} (hz : z ∈ L.rational) (e : N.value z ≠ 0) : N.good z :=
  ⟨hz,0,by simpa⟩

theorem good_shift {z : V} (hz : N.good z) (b : M) :
    N.good (z + half (L.ι b)) := by
  obtain ⟨hr,m,hm⟩ := hz
  refine ⟨L.rational.add_mem hr (L.rational_half (L.rational_period _)),m-b,?_⟩
  rwa [map_sub,half_sub,add_assoc,add_sub_cancel]

theorem good_neg {z : V} (hz : N.good z) : N.good (-z) := by
  obtain ⟨hr,m,hm⟩ := hz
  exact ⟨L.rational.neg_mem hr,-m,by rw [map_neg,half_neg,← neg_add,N.value_neg]; exact hm⟩

theorem good_zero : N.good 0 := by
  obtain ⟨w,hw,h⟩ := N.value_unit
  rw [← map_nsmul,two_smul,L.proj_zero] at hw
  obtain ⟨m,hm⟩ := hw
  exact ⟨L.rational.zero_mem,m,by rw [zero_add,hm,half_twice,h]; exact one_ne_zero⟩

variable (h₂ : O.valuation 2 = 1)
include h₂

theorem reflect_nonzero {z : Four} (hz : ∀ i, z i ∈ L.rational)
    (h : ∀ i, N.value (z i) ≠ 0) :
    ∃ t : Characteristic, ∀ i, N.value (r z (L.ι (L.rep t)) i) ≠ 0 := by
  obtain ⟨c,hc,add⟩ := N.riemann h₂
  have cn : c ≠ 0 := by
    have hn : (2:κ O) ≠ 0 := (val_two_iff O).mp h₂
    have h16 : (16:κ O) ≠ 0 := by rw [show (16:κ O) = 2^4 by ring]; exact pow_ne_zero _ hn
    exact fun h => h16 (by rw [← hc,h,zero_pow (by decide)])
  have e := add z hz
  by_contra! no
  rw [Finset.sum_eq_zero (by
    intro t _
    obtain ⟨i,hi⟩ := no t
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi,mul_zero])] at e
  exact mul_ne_zero cn (Finset.prod_ne_zero_iff.mpr fun i _ => h i) e.symm

theorem reflect4 {x y u v : V} (hx : x ∈ L.rational) (hy : y ∈ L.rational)
    (hu : u ∈ L.rational) (hv : v ∈ L.rational)
    (nx : N.value x ≠ 0) (ny : N.value y ≠ 0) (nu : N.value u ≠ 0) (nv : N.value v ≠ 0) :
    ∃ t : Characteristic, ∀ i, N.value (r ![x,y,u,v] (L.ι (L.rep t)) i) ≠ 0 := by
  refine N.reflect_nonzero h₂ ?_ ?_
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hu
    · exact hv
  · intro i
    fin_cases i
    · exact nx
    · exact ny
    · exact nu
    · exact nv

theorem good_double {z : V} (hz : N.good z) : N.good (z+z) := by
  obtain ⟨hr,m,hm⟩ := hz
  let x := z + half (L.ι m)
  have hx : x ∈ L.rational := L.rational.add_mem hr (L.rational_half (L.rational_period m))
  have nx : N.value x ≠ 0 := hm
  have nn : N.value (-x) ≠ 0 := by rw [N.value_neg]; exact nx
  obtain ⟨t,ht⟩ := N.reflect4 h₂ hx hx hx (L.rational.neg_mem hx) nx nx nx nn
  have a : N.value (r (testFour x) (L.ι (L.rep t)) 3) ≠ 0 := ht 3
  rw [r,s_test,show testFour x 3 = -x by rfl] at a
  have k : N.good (-x-x) :=
    ⟨L.rational.sub_mem (L.rational.neg_mem hx) hx,L.rep t,a⟩
  have e := N.good_shift (N.good_neg k) (-(m+m))
  rw [map_neg,map_add,half_neg,half_twice] at e
  rwa [show -(-x-x)+ -L.ι m = z+z by
    unfold x
    conv_lhs => arg 2; rw [← twice_half (L.ι m)]
    abel] at e

theorem good_midpoint {x y : V} (hx : x ∈ L.rational) (hy : y ∈ L.rational)
    (nx : N.value x ≠ 0) (ny : N.value y ≠ 0) : N.good (half (x+y)) := by
  obtain ⟨w,hw,ew⟩ := N.value_unit
  have rw' := (L.rational_iff w).mpr ⟨2,by decide,hw⟩
  rw [← map_nsmul,two_smul,L.proj_zero] at hw
  obtain ⟨m,hm⟩ := hw
  have wn : N.value w ≠ 0 := fun a => one_ne_zero (ew.symm.trans a)
  have nw : N.value (-w) ≠ 0 := by rw [N.value_neg]; exact wn
  let z : Four := ![x,y,w,-w]
  obtain ⟨t,ht⟩ := N.reflect4 h₂ hx hy rw' (L.rational.neg_mem rw') nx ny wn nw
  have a : N.value (r z (L.ι (L.rep t)) 2) ≠ 0 := ht 2
  have e : s z = half (x+y) := by simp [s,z,Fin.sum_univ_four]
  rw [r,e,show z 2 = w by rfl] at a
  have h := N.good_neg (show N.good (w-half (x+y)) from
    ⟨L.rational.sub_mem rw' (L.rational_half (L.rational.add_mem hx hy)),L.rep t,a⟩)
  have k := N.good_shift h m
  rwa [hm,half_twice,neg_sub,sub_add_cancel] at k

theorem good_add {x y : V} (hx : N.good x) (hy : N.good y) : N.good (x+y) := by
  obtain ⟨rx,m,hm⟩ := hx
  obtain ⟨ry,n,hn⟩ := hy
  have e := N.good_double h₂ (N.good_midpoint h₂
    (L.rational.add_mem rx (L.rational_half (L.rational_period m)))
    (L.rational.add_mem ry (L.rational_half (L.rational_period n))) hm hn)
  rw [twice_half] at e
  have h := N.good_shift e (-(m+n))
  rw [map_neg,map_add,half_neg,half_add] at h
  rwa [show x+half (L.ι m)+(y+half (L.ι n)) + -(half (L.ι m)+half (L.ι n)) = x+y by abel] at h

def domain (h₂ : O.valuation 2 = 1) : AddSubgroup V where
  carrier := {z | N.good z}
  zero_mem' := N.good_zero
  add_mem' := N.good_add h₂
  neg_mem' := N.good_neg

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.good_add
