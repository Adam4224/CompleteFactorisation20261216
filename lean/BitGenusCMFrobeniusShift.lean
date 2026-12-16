module

public import BitGenusCMFourth

@[expose] public section

/-! Frobenius intertwines translated theta functions up to a scalar independent of the evaluation point. -/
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

open Precision
variable {μ : O.ValueGroup} {z : Q L} {P : V → ℂ}


namespace Similitude
variable {p : ℕ} (S : L.Similitude p)

theorem translated_power (T : N.Frame) {h : V} (hh : h ∈ L.rational) {a : κ O}
    (e : ∀ z ∈ L.rational, N.value (S.A z) =
        a * (red O (phase h (-z)) * N.value (z+h)) ^ p)
    {x y : V} (hy : y ∈ L.rational) (hx : x ∈ L.rational) :
    red O (τ (S.A y) N.f.unitary (S.A x)) =
      (a * red O (phase y h)^p) * red O (τ (y+h) N.f.unitary x)^p := by
  have xy := L.rational.add_mem hx hy
  have yh := L.rational.add_mem hy hh
  have r := val_phase O hy (L.rational.neg_mem hx)
  have s := val_phase O hh (L.rational.neg_mem xy)
  have f := N.integral T.two (L.rational.add_mem xy hh)
  have d : red O (phase y (-x)) * (red O (phase h (-(x+y))) * N.value (x+y+h)) =
      red O (phase y h) * red O (τ (y+h) N.f.unitary x) := by
    have g : red O (τ h N.f.unitary (x+y)) =
        red O (phase h (-(x+y))) * N.value (x+y+h) :=
      red_mul s.le f
    rw [← g,← red_mul r.le (by rw [translate_val hh xy]; exact f),
      ← red_mul (val_phase O hy hh).le (by
        rw [translate_val yh hx,← add_assoc]; exact f)]
    exact congrArg (red O) (τ_mul y h N.f.unitary x)
  rw [τ,← map_neg,phase_scale,← map_add,red_mul (pow_bound r.le p)
    (N.integral T.two (linear_rat _ S.period xy)),red_pow r.le]
  change _ * N.value (S.A (x+y)) = _
  rw [e _ xy,mul_left_comm,← mul_pow,d,mul_pow,mul_assoc]

structure Lift (N : L.Normalized O) (S : L.Similitude p) : Prop where
  frame : N.Frame
  odd : Odd p
  dual : ∀ x, S.A (S.B x) = (p:ℂ) • x
  comparison : ∃ (m : M) (a : κ O), a ≠ 0 ∧ ∀ z ∈ L.rational,
    N.value (S.A z) = a * (red O (phase (half (L.ι m)) (-z)) * N.value (z+half (L.ι m))) ^ p

variable {S}
theorem Lift.wave (h : Lift N S) (t : Digits 4) :
    ∃ (d : ℂ) (G : V → ℂ), O.valuation d ≤ 1 ∧ L.Level O 16 G ∧
      ∀ z ∈ L.rational, red O (N.wave 4 t (S.A z)) = red O d * red O (G z)^p := by
  obtain ⟨m,a,_,e⟩ := h.comparison
  let y := L.divide 4 (L.nth 4 t)
  have hy : y ∈ L.rational := L.rational_divide _
  obtain ⟨b,i,j,r,s⟩ := S.lifts h.odd h.dual (L.nth 4 t) (L.divide_mul (by decide : 4 ≠ 0) _)
  have hb : b ∈ L.rational := (L.rational_iff _).mpr
    ⟨4,by decide,by rw [← map_nsmul,r,L.proj_period]⟩
  obtain ⟨u,hu,f⟩ := offset_scalar (N := N) hy j
  obtain ⟨d,hd,v⟩ := lift_scalar (red O u * (a * red O (phase b (half (L.ι m)))^p))
  have k : (4:ℕ) • (b+half (L.ι m)) = L.ι (i+(m+m)) := by
    rw [smul_add,r,show (4:ℕ) • half (L.ι m) = L.ι m + L.ι m by
      rw [show 4 = 2+2 by decide,add_smul,two_smul,twice_half],map_add,map_add]
  refine ⟨d,_,hd,grade_wave h.frame k,fun z hz => ?_⟩
  have hx := L.rational.nsmul_mem hz 4
  change red O (τ y N.f.unitary (4 • S.A z)) = _
  rw [← map_nsmul,f,show y+L.ι j = S.A b from s.symm,
    red_mul hu.le (by rw [translate_val (linear_rat _ S.period hb) (linear_rat _ S.period hx)]
                      exact N.integral h.frame.two (L.rational.add_mem (linear_rat _ S.period hx)
                        (linear_rat _ S.period hb))),
    S.translated_power h.frame (L.rational_half (L.rational_period _)) e hb hx,v,← mul_assoc (red O u)]
end Similitude

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.Lift.wave
