module

public import BitGenusCMHorizontalRank

@[expose] public section

/-! Frobenius on theta values, with its multiplier and characteristic correction. -/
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


variable {p : ℕ} [Fact p.Prime] [CharP (κ O) p]
namespace Similitude
variable (S : L.Similitude p)

theorem comparison (T : N.Frame) (hp : O.valuation p < 1) (large : 8100 ≤ p) (h : N.Contract S)
    (dual : ∀ x, S.A (S.B x) = (p:ℂ) • x) :
    ∃ (m : M) (a : κ O), a ≠ 0 ∧
      (∀ b, S.signs N.char b = L.χ N.char b ^ p * phase (L.ι b) (L.ι m)) ∧
      ∀ z ∈ L.rational, N.value (S.A z) =
        a * (red O (phase (half (L.ι m)) (-z)) * N.value (z+half (L.ι m))) ^ p := by
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨m,ratio,g⟩ := S.power_sector T hp odd
  have f := S.pull_sector T hp h
  obtain ⟨w,hw,_,u,_⟩ := N.center 0
  let t := half (L.ι m)
  have ht := L.rational_half (L.rational_period m)
  have nf : L.image O (fun z => N.f.unitary (S.A z)) ≠ 0 := by
    let x := divV p (S.B w)
    have hx : x ∈ L.rational := divV_rat (linear_rat _ S.adjoint_period hw)
    have e : S.A x = w := by
      unfold x divV
      rw [map_smul,dual,inv_smul_smul₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p:ℂ) ≠ 0)]
    intro eq
    have a := (image_zero f.bound).mp eq x hx
    dsimp only at a
    rw [e,u,map_one] at a
    exact lt_irrefl _ a
  have ng : L.image O (fun z => shift 1 t N.f.unitary z ^ p) ≠ 0 := by
    intro eq
    have hx := L.rational.sub_mem hw ht
    have a := (image_zero g.bound).mp eq _ hx
    rw [map_pow,shift_mag ht hx,sub_add_cancel,u,map_one,one_pow] at a
    exact lt_irrefl _ a
  obtain ⟨a,ua,e⟩ := sector_proportional T hp large f g nf ng
  refine ⟨m,a,ua,ratio,fun z hz => ?_⟩
  have r := congrFun e (⟨z,hz⟩ : Q L)
  have b := N.integral T.two (L.rational.add_mem hz ht)
  have v := val_phase O ht (L.rational.neg_mem hz)
  simp only [Pi.smul_apply,smul_eq_mul,image,shift,pow_one] at r
  rw [red_pow (val_mul v.le b),red_mul v.le b] at r
  exact r

omit [Fact p.Prime] [CharP (κ O) p] in
theorem zero_equiv (a : κ O) (ha : a ≠ 0) (pos : 0 < p) (m : M)
    (e : ∀ z ∈ L.rational, N.value (S.A z) =
      a * (red O (phase (half (L.ι m)) (-z)) * N.value (z+half (L.ι m))) ^ p)
    {z : V} (hz : z ∈ L.rational) :
    N.value (S.A z) = 0 ↔ N.value (z+half (L.ι m)) = 0 := by
  have u := red_ne (val_phase O (L.rational_half (L.rational_period m)) (L.rational.neg_mem hz))
  rw [e z hz,mul_eq_zero,or_iff_right ha,pow_eq_zero_iff pos.ne',mul_eq_zero,or_iff_right u]
end Similitude

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.comparison
