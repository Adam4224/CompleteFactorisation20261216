module

public import BitGenusCMParallelogram

@[expose] public section

/-! Dyadic size estimates and strict positivity from continuity at zero. -/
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

open Filter
open scoped Topology
variable (h₂ : O.valuation 2 = 1)
include h₂

theorem bound_sum {x y : V} (hx : x ∈ L.rational) (hy : y ∈ L.rational) :
    N.size x ^ 2 * N.size y ^ 2 ≤ N.size (x+y) := by
  exact (N.lower h₂ hx hy).trans ((mul_le_mul_of_nonneg_left
    (N.size_le h₂ (L.rational.sub_mem hx hy)) zero_le).trans (by rw [mul_one]))

theorem bound_double {x : V} (hx : x ∈ L.rational) :
    N.size x ^ 4 ≤ N.size (x+x) := by
  rw [show (4:ℕ) = 2+2 from rfl,pow_add]
  exact N.bound_sum h₂ hx hx

theorem bound_dyadic {x : V} (hx : x ∈ L.rational) (r : ℕ) {a : ℕ} (ha : a ≤ 2^r) :
    N.size x ^ (4^r) ≤ N.size (a • x) := by
  induction r generalizing a with
  | zero =>
    rw [pow_zero] at ha
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl|rfl
    · simpa [N.size_zero h₂] using N.size_le h₂ hx
    · simp
  | succ r ih =>
    let b := a/2
    rw [pow_succ] at ha
    have e := ih (a := b) (by unfold b; omega)
    have f := ih (a := a-b) (by unfold b; omega)
    have s := N.bound_sum h₂ (L.rational.nsmul_mem hx b) (L.rational.nsmul_mem hx (a-b))
    rw [← add_smul,Nat.add_sub_of_le (by unfold b; omega : b ≤ a)] at s
    rw [pow_succ,pow_mul,show (4:ℕ) = 2+2 from rfl,pow_add]
    exact (mul_le_mul (pow_le_pow_left₀ zero_le e _) (pow_le_pow_left₀ zero_le f _) zero_le zero_le).trans s

theorem positive {x : V} (hx : x ∈ L.rational) : 0 < N.size x := by
  by_contra! h
  have h₀ := le_antisymm h zero_le
  let u := fun n : ℕ => (((2:ℂ)⁻¹)^n) • x
  have step (n) : u (n+1) = half (u n) := by simp only [u,half,pow_succ',mul_smul]
  have alln (n) : u n ∈ L.rational ∧ N.size (u n) = 0 := by
    induction n with
    | zero => simpa [u] using And.intro hx h₀
    | succ n ih =>
      rw [step]
      have r := L.rational_half ih.1
      have e := N.bound_double h₂ r
      rw [twice_half,ih.2] at e
      exact ⟨r,by_contra fun ne => (pow_ne_zero _ ne) (le_antisymm e zero_le)⟩
  have zero (n) : N.f.val (u n) = 0 := by
    obtain ⟨r,e⟩ := alln n
    have a := N.mag_le r
    rw [e,mag,nonpos_iff_eq_zero,Valuation.zero_iff] at a
    rw [← N.f.unweight (u n),a,zero_mul]
  have lim : Tendsto u atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (2:ℂ)⁻¹) (by norm_num)
    simpa [u] using h.smul_const x
  have l := (N.f.continuous.tendsto 0).comp lim
  simp only [Function.comp_def,zero] at l
  exact N.nonzero (tendsto_nhds_unique l tendsto_const_nhds)

theorem halve {x : V} (hx : x ∈ L.rational) :
    ∃ (y : V) (b : M), y ∈ L.rational ∧ y+y = x + half (L.ι b) ∧ N.size x ≤ N.size y ^ 4 := by
  obtain ⟨m,hm⟩ := N.attain x
  obtain ⟨b,hb⟩ := N.mag_unit
  let a := x + half (L.ι m)
  let w := half (L.ι b)
  let y := half (a+w)
  let v := half (a-w)
  have ra := L.rational.add_mem hx (L.rational_half (L.rational_period m))
  have rw' := L.rational_half (L.rational_period b)
  have ry : y ∈ L.rational := L.rational_half (L.rational.add_mem ra rw')
  have rv : v ∈ L.rational := L.rational_half (L.rational.sub_mem ra rw')
  refine ⟨y,m+b,ry,?_,?_⟩
  · unfold y a w
    rw [twice_half,map_add,half_add,add_assoc]
  have e := N.upper h₂ ry rv
  have eq : v = y + half (L.ι (-b)) := by
    unfold y v w
    rw [map_neg,half_neg,half_sub,half_add a (half _)]
    conv_rhs => arg 2; rw [← twice_half (half (L.ι b))]
    abel
  have h1 : y+v = a := by
    unfold y v
    rw [← half_add,show a+w+(a-w) = a+a by abel,half_twice]
  have h2 : y-v = w := by
    unfold y v
    rw [← half_sub,show a+w-(a-w) = w+w by abel,half_twice]
  rw [prodMag,h1,h2,show N.mag w = 1 from hb,mul_one,eq,N.size_shift ry,← pow_add] at e
  exact hm.le.trans e

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.halve
