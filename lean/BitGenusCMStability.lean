module

public import BitGenusCMCenter

@[expose] public section

/-! The domain of the Kummer coordinates is stable under adjoints of
integral Hermitian similitudes, even when their degree is not a unit. -/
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

variable {p k n : ℕ} {O : ValuationSubring ℂ}

namespace Similitude
variable (S : L.Similitude p)

theorem combine_bounded [NeZero k] {F G : V → ℂ}
    (hf : L.Bounded O F) (hg : L.Bounded O G) :
    L.Bounded O (S.combine k n F G) := by
  intro z hz
  rw [combine,map_mul,map_pow,map_pow]
  have a := pow_le_one₀ zero_le (hf _ (linear_rat _ S.period (divV_rat (k := k) hz))) (n := 2)
  have b := pow_le_one₀ zero_le (hg _ (divV_rat (k := k) hz)) (n := n)
  exact (mul_le_mul_of_nonneg_right a zero_le).trans (by rw [one_mul]; exact b)

theorem padding (p : ℕ) (h₂ : O.valuation 2 = 1) :
    ∃ k n : ℕ, k ≠ 0 ∧ Even k ∧ O.valuation k = 1 ∧ 2*p+2*n = k^2 := by
  let d := 2^p
  have hd : p < d := Nat.lt_two_pow_self
  refine ⟨2*d,2*d^2-p,by omega,⟨d,two_mul _⟩,?_,?_⟩
  · unfold d
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,map_mul,map_pow,h₂,one_pow,mul_one]
  · have : p ≤ 2*d^2 := by nlinarith
    rw [← mul_add,Nat.add_sub_of_le this]
    ring

variable (N : L.Normalized O) (h₂ : O.valuation 2 = 1)
include h₂

theorem center_good {u w : V} (hu : u ∈ L.rational) (hw : w ∈ L.rational)
    (vu : N.value u ≠ 0) (vw : N.value w ≠ 0) [NeZero k] (hk : Even k)
    (vk : O.valuation k = 1) (e : 2*p+2*n = k^2) :
    N.good ((2:ℕ) • S.B u + (2*n) • w) := by
  let x := (2:ℕ) • S.B u + (2*n) • w
  let F := S.combine k (2*n) (τ u N.f.unitary) (τ w N.f.unitary)
  have rx : x ∈ L.rational := L.rational.add_mem
    (L.rational.nsmul_mem (linear_rat _ S.adjoint_period hu) _) (L.rational.nsmul_mem hw _)
  have hf : L.Bounded O N.f.unitary := fun _ h => N.integral h₂ h
  have hF : L.Bounded O F := S.combine_bounded (hf.translate hu) (hf.translate hw)
  have hol : Hol F := S.hol_combine e ((section_Hol _).translate _) ((section_Hol _).translate _)
  have one {a : V} (ha : a ∈ L.rational) (nz : N.value a ≠ 0) : O.valuation (N.f.unitary a) = 1 :=
    le_antisymm (hf a ha) (not_lt.mp (mt (N.value_zero h₂ ha).mpr nz))
  have v : O.valuation (τ (-divV k x) F (divV k x)) = 1 := by
    rw [translate_val (L.rational.neg_mem (divV_rat rx)) (divV_rat rx),add_neg_cancel]
    simp [F,combine,divV,τ,one hu vu,one hw vw]
  have g := N.good_of_fixed h₂ hk vk (hol.translate _) (S.center_fixed e N.f u w)
    (hF.translate (L.rational.neg_mem (divV_rat rx))) (divV_rat rx) v
  rwa [mul_divV] at g

omit h₂ in
theorem half_good (m : M) : N.good (half (L.ι m)) := by
  simpa only [zero_add] using N.good_shift N.good_zero m

theorem twice_good {x : V} (hx : N.good x) : N.good ((2:ℕ) • S.B x) := by
  obtain ⟨k,n,hk,ev,vk,e⟩ := padding p h₂
  let : NeZero k := ⟨hk⟩
  obtain ⟨w,hw,nw⟩ := N.value_unit
  have rw' : w ∈ L.rational := (L.rational_iff _).mpr ⟨2,by decide,hw⟩
  have gw : w ∈ N.domain h₂ := N.good_of_value rw' (by rw [nw]; exact one_ne_zero)
  obtain ⟨hr,m,hm⟩ := hx
  have g := S.center_good N h₂ (L.rational.add_mem hr (L.rational_half (L.rational_period m))) rw'
    hm (by rw [nw]; exact one_ne_zero) ev vk e
  have u := (N.domain h₂).sub_mem g ((N.domain h₂).nsmul_mem gw (2*n))
  obtain ⟨b,hb⟩ := S.adjoint_period m
  rw [add_sub_cancel_right,map_add,smul_add,← map_nsmul S.B 2 (half _),two_smul ℕ (half _),twice_half,hb] at u
  have v := (N.domain h₂).sub_mem u (N.good_double h₂ (half_good N b))
  rwa [twice_half,add_sub_cancel_right] at v

theorem stable {x : V} (hx : N.good x) : N.good (S.B x) := by
  obtain ⟨rx,m,nx⟩ := hx
  obtain ⟨w,hw,nw⟩ := N.value_unit
  have rw' : w ∈ L.rational := (L.rational_iff _).mpr ⟨2,by decide,hw⟩
  rw [← map_nsmul,two_smul,L.proj_zero] at hw
  obtain ⟨a,ha⟩ := hw
  have g := S.twice_good N h₂ (N.good_midpoint h₂
    (L.rational.add_mem rx (L.rational_half (L.rational_period m))) rw' nx
    (by rw [nw]; exact one_ne_zero))
  rw [← map_nsmul,two_smul,twice_half,map_add,map_add,show w = half (L.ι a) by
    rw [ha,half_twice]] at g
  have h (m : M) : N.good (S.B (half (L.ι m))) := by
    obtain ⟨b,hb⟩ := S.adjoint_period m
    rw [half,map_smul,hb]
    exact half_good N _
  have u := (N.domain h₂).sub_mem ((N.domain h₂).sub_mem g (h a)) (h m)
  rwa [add_sub_cancel_right,add_sub_cancel_right] at u

end Similitude
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.stable
