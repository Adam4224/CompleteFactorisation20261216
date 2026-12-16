module

public import BitGenusCMEigenspaces

@[expose] public section

/-! Independent horizontal sections with a common sign system produce k⁴ independent copies after rescaling. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}


variable {p : ℕ} {c : M → ℂ} [NeZero k] {I : Type} [Fintype I] {H : I → V → ℂ}

theorem packet_li (h : ∀ i, Sector N p c (H i))
    (li : LinearIndependent (κ O) (fun i => L.image O (H i))) (t : Digits k) :
    LinearIndependent (κ O) (fun i => L.image O (L.packet p k t (H i))) := by
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro d e
  apply li d
  funext x
  let a := L.divide k (L.nth k t)
  let y := divV k (x.val - a)
  have ha : a ∈ L.rational := L.rational_divide _
  have hy : y ∈ L.rational := divV_rat (L.rational.sub_mem x.property ha)
  have r : k • y = x.val-a := mul_divV _
  have u : O.valuation (phase a (-(k • y))^p) = 1 := by
    rw [map_pow,val_phase O ha (L.rational.neg_mem (L.rational.nsmul_mem hy k)),one_pow]
  have w := congrFun e (⟨y,hy⟩ : Q L)
  have b (i) : L.image O (L.packet p k t (H i)) ⟨y,hy⟩ =
      red O (phase a (-(k • y))^p) * L.image O (H i) x := by
    change red O (phase a (-(k • y))^p * H i (k • y + a)) = _
    rw [show k • y + a = x.val by rw [r,sub_add_cancel],red_mul u.le ((h i).bound _ x.property)]
    rfl
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at w ⊢
  apply mul_left_cancel₀ (red_ne u)
  rw [Finset.mul_sum,mul_zero]
  rw [Finset.sum_congr rfl (fun i _ => congrArg (d i * ·) (b i))] at w
  simp_rw [mul_left_comm (d _) (red O _)] at w
  exact w

variable [Fact p.Prime] [CharP (κ O) p]

theorem packet_rank (T : N.Frame) (hp : O.valuation p < 1) (hk : Even k)
    (uk : O.valuation k = 1) (h : ∀ i, Sector N p c (H i))
    (li : LinearIndependent (κ O) (fun i => L.image O (H i)))
    {r : ℕ} [NeZero r] (hr : Even r) (ur : O.valuation r = 1)
    (big : k^2*p + 64*p ≤ r^2) :
    k^4 * Fintype.card I * p^2 ≤ r^4 := by
  have a := eigen_blocks (L.deck O p k c) (fun m t => red O (L.angle p k m t))
    (fun _ _ => angle_injective uk) (fun t i => L.image O (L.packet p k t (H i)))
    (fun m t i => (h i).eigen t m) (packet_li h li)
  have b := rank_horizontal T (fun i : Digits k × I => (h i.2).packet_flat T hp hk uk i.1) a
    (by rw [sq]; exact (hk.mul_right _).mul_right _)
    (by rw [Nat.cast_mul,CharP.cast_eq_zero (κ O) p,mul_zero]) hr ur big
  simpa [Digits,ZMod.card] using b

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.packet_rank
