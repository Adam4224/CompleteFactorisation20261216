module

public import BitGenusCMWronskian

@[expose] public section

/-! Track the residual character of a translated section. Pairing
theta functions cancels the signs, and adding the displacements
tracks the remaining phases. -/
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
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

structure Twisted (L : Periods M) (O : ValuationSubring ℂ) (n : ℕ) (a : V) (F : V → ℂ) : Prop where
  hol : Degree n F
  law : ∀ (b : M) (z : V), F (z+L.ι b) =
    phase (L.ι b) a ^ 2 * (phase (L.ι b) z ^ n * F z)
  bound : L.Bounded O F

theorem Twisted.mul {a b : V} (h : L.Twisted O n a F) (g : L.Twisted O m b G) :
    L.Twisted O (n+m) (a+b) (fun z => F z * G z) := by
  refine ⟨h.hol.mul g.hol,fun i z => ?_,fun z hz => ?_⟩
  · rw [h.law,g.law,phase_add',mul_pow,pow_add]
    ring
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (h.bound _ hz) zero_le).trans (by rw [one_mul]; exact g.bound z hz)

theorem Twisted.level {a : V} (h : L.Twisted O n a F) (e : a = 0) : L.Level O n F :=
  ⟨h.hol,fun b z => by rw [h.law,e,phase_zero',one_pow,one_mul],h.bound⟩

namespace Normalized
variable (N : L.Normalized O)

def twin (a b z : V) := shift 1 a N.f.unitary z * shift 1 b N.f.unitary z

theorem twin_hol (a b : V) : Degree 2 (N.twin a b) :=
  ((degree_one N.f).shifted a).mul ((degree_one N.f).shifted b)

theorem twin_zero (a b : V) : N.twin a b 0 = N.f.unitary a * N.f.unitary b := by
  simp [twin,shift]

def d (v z : V) := D 1 N.f.unitary v z

theorem d_neg (v z : V) : N.d v (-z) = -N.d v z :=
  (degree_one N.f).D_odd N.symmetric v z

theorem twin_grad (v a b : V) :
    D 2 (N.twin a b) v 0 = N.d v a * N.f.unitary b + N.f.unitary a * N.d v b := by
  have h := degree_one N.f
  unfold twin
  rw [(h.shifted a).D_mul (h.shifted b),h.D_translate,h.D_translate]
  simp [shift,d]

theorem shift_law (m : M) (a z : V) :
    shift 1 a N.f.unitary (z+L.ι m) =
      phase (L.ι m) a ^ 2 * (L.χ N.char m * phase (L.ι m) z * shift 1 a N.f.unitary z) := by
  simp only [shift,pow_one]
  rw [neg_add,phase_add',phase_neg' a (L.ι m),phase_swap (L.ι m) a,inv_inv,
    add_right_comm z,N.f.unitary_period,phase_add']
  ring

variable (h₂ : O.valuation 2 = 1)
include h₂

theorem twisted {a b : V} (ha : a ∈ L.rational) (hb : b ∈ L.rational) :
    L.Twisted O 2 (a+b) (N.twin a b) := by
  refine ⟨N.twin_hol a b,fun i z => ?_,fun z hz => ?_⟩
  · rw [twin,twin,N.shift_law,N.shift_law,phase_add']
    linear_combination (phase (L.ι i) a * phase (L.ι i) b * phase (L.ι i) z) ^ 2 *
      shift 1 a N.f.unitary z * shift 1 b N.f.unitary z * L.χ_sq N.char i
  · rw [twin,map_mul,shift_mag ha hz,shift_mag hb hz]
    refine (mul_le_mul_of_nonneg_right (N.integral h₂ (L.rational.add_mem hz ha)) zero_le).trans ?_
    rw [one_mul]
    exact N.integral h₂ (L.rational.add_mem hz hb)

theorem even_pair {a : V} (ha : a ∈ L.rational) : L.Level O 2 (N.twin a (-a)) :=
  (N.twisted h₂ ha (L.rational.neg_mem ha)).level (add_neg_cancel _)

include N in
theorem pair_unit : ∃ P : V → ℂ, L.Level O 2 P ∧ P 0 = 1 ∧ ∀ v, D 2 P v 0 = 0 := by
  obtain ⟨a,ha,e⟩ := N.unit
  exact ⟨N.twin a (-a),N.even_pair h₂ ((L.rational_iff _).mpr ⟨2,by decide,ha⟩),
    by rw [twin_zero,N.symmetric,e,one_mul],fun v => by rw [twin_grad,N.symmetric,d_neg]; ring⟩

theorem pair_at (all : ∀ x ∈ L.rational, N.good x) {x : V} (hx : x ∈ L.rational) :
    ∃ P : V → ℂ, L.Level O 2 P ∧ O.valuation (P x) = 1 := by
  obtain ⟨m,hm⟩ := N.attain x
  have e := hm.symm.trans ((N.size_one h₂ hx).mpr (all _ hx))
  have ha := L.rational_half (L.rational_period m)
  refine ⟨_,N.even_pair h₂ ha,?_⟩
  rw [twin,map_mul,shift_mag ha hx,shift_mag (L.rational.neg_mem ha) hx]
  have p : L.proj (x + -half (L.ι m)) = L.proj (x+half (L.ι m)) := by
    rw [eq_comm,← sub_eq_zero,← map_sub,show x+half (L.ι m)-(x+ -half (L.ι m)) =
      half (L.ι m)+half (L.ι m) by abel,twice_half,proj_period]
  rw [val_congr N.f O (L.rational.add_mem hx (L.rational.neg_mem ha)) p]
  exact (congrArg₂ (· * ·) e e).trans (one_mul _)

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.pair_at
