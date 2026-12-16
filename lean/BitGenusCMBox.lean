module

public import BitGenusCMPacking

@[expose] public section

/-! Small combinations of four integral endomorphisms. The power in
the size bound grows quadratically with the side of the coefficient box. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

variable {O : ValuationSubring ℂ}

namespace Normalized
variable (N : L.Normalized O)

abbrev Actions := Fin 4 → Module.End ℂ V
def combo (A : Actions) (u : Fin 4 → ℕ) (x : V) := ∑ i, u i • A i x

def Integral (L : Periods M) (A : Actions) : Prop :=
  ∀ i m, ∃ b, A i (L.ι m) = L.ι b

def Controlled (A : Actions) (C : ℕ) : Prop :=
  ∀ i x, x ∈ L.rational → N.size x ^ C ≤ N.size (A i x)

theorem combo_kill {A : Actions} (per : Integral L A) {x : V} {n : ℕ}
    (hx : n • L.proj x = 0) (u : Fin 4 → ℕ) :
    n • L.proj (combo A u x) = 0 := by
  rw [← map_nsmul,proj_zero] at hx
  obtain ⟨m,hm⟩ := hx
  rw [combo,map_sum,Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨b,hb⟩ := per i m
  rw [map_nsmul,smul_comm,← map_nsmul L.proj n,← map_nsmul (A i) n,← hm,hb,proj_period,smul_zero]

theorem combo_rat {A : Actions} (per : Integral L A) {x : V} (hx : x ∈ L.rational)
    (u : Fin 4 → ℕ) : combo A u x ∈ L.rational :=
  L.rational.sum_mem (fun i _ => L.rational.nsmul_mem (linear_rat _ (per i) hx) _)

variable (h₂ : O.valuation 2 = 1)
include h₂
theorem size_add {a : O.ValueGroup} {x y : V} (hx : x ∈ L.rational) (hy : y ∈ L.rational)
    (e : a ≤ N.size x) (f : a ≤ N.size y) : a^4 ≤ N.size (x+y) := by
  rw [show (4:ℕ) = 2+2 by decide,pow_add]
  exact (mul_le_mul (pow_le_pow_left₀ zero_le e _) (pow_le_pow_left₀ zero_le f _)
    zero_le zero_le).trans (N.bound_sum h₂ hx hy)

theorem combo_bound {A : Actions} {C : ℕ} (per : Integral L A) (h : N.Controlled A C)
    (r : ℕ) (u : Fin 4 → ℕ) (hu : ∀ i, u i ≤ 2^r) {x : V} (hx : x ∈ L.rational) :
    N.size x ^ (16*C*4^r) ≤ N.size (combo A u x) := by
  let v (i : Fin 4) := u i • A i x
  have hv (i) : v i ∈ L.rational := L.rational.nsmul_mem (linear_rat _ (per i) hx) _
  have e (i) : N.size x ^ (C * 4^r) ≤ N.size (v i) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ zero_le (h i x hx) _).trans
      (N.bound_dyadic h₂ (linear_rat _ (per i) hx) r (hu i))
  have l := N.size_add h₂ (L.rational.add_mem (hv 0) (hv 1)) (L.rational.add_mem (hv 2) (hv 3))
    (N.size_add h₂ (hv 0) (hv 1) (e _) (e _)) (N.size_add h₂ (hv 2) (hv 3) (e _) (e _))
  rw [combo,Fin.sum_univ_four,add_assoc (_+_),show 16*C*4^r = (C*4^r*4)*4 by ring,
    pow_mul,pow_mul]
  exact l

abbrev Cube (r : ℕ) := Fin 4 → Fin (2^r)
def digits {r : ℕ} (t : Cube r) : Fin 4 → ℕ := fun i => (t i).val

theorem combo_diff {A : Actions} {C : ℕ} (per : Integral L A) (h : N.Controlled A C)
    {r : ℕ} (t u : Cube r) {x : V} (hx : x ∈ L.rational) :
    N.size x ^ (64*C*4^r) ≤ N.size (combo A (digits t) x - combo A (digits u) x) := by
  have e (v : Cube r) := N.combo_bound h₂ per h r (digits v) (fun i => (v i).isLt.le) hx
  have hu := combo_rat per hx (digits u)
  have l := N.size_add h₂ (combo_rat per hx (digits t)) (L.rational.neg_mem hu) (e t)
    (by rw [N.size_neg hu]; exact e u)
  rw [sub_eq_add_neg,show 64*C*4^r = 16*C*4^r*4 by ring,pow_mul]
  exact l

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.combo_diff
