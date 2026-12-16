module

public import BitGenusCMSector

@[expose] public section

/-! Translation and dilation of horizontal sections of level p. -/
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


variable {p : ℕ} {c : M → ℂ}
namespace Sector
variable (h : Sector N p c F)
include h

theorem translated (a : V) (m : M) (z : V) :
    shift p a F (z+L.ι m) =
      phase (L.ι m) a ^ (2*p) * (c m * phase (L.ι m) z ^ p * shift p a F z) := by
  rw [shift,shift,add_right_comm z,h.law,phase_add',neg_add,phase_add',phase_neg' a (L.ι m),
    phase_swap (L.ι m) a,inv_inv,mul_pow,mul_pow,pow_mul',sq]
  ring

theorem flat_translate (T : N.Frame) (hp : O.valuation p < 1)
    {a : V} (ha : a ∈ L.rational) (tor : k • L.proj a = 0) (uk : O.valuation k = 1) :
    N.Horizontal p (shift p a F) := by
  intro v hv x hx
  have u := hv.G_tor T ha tor
  rw [uk,one_mul] at u
  have r := O.valuation.map_sub_le u (hv.G_add T hx ha)
  rw [show N.G v a - (N.G v x + N.G v a - N.G v (x+a)) =
    N.G v (x+a) - N.G v x by ring] at r
  have s := L.rational.add_mem hx ha
  have z := O.valuation.map_add_lt (h.flat v hv _ s) (val_lt_mul (val_lt_mul hp r) (h.bound _ s))
  rw [δ,h.hol.D_translate,shift]
  have a₁ : O.valuation (phase a (-x)^p) ≤ 1 := by
    rw [map_pow,val_phase O ha (L.rational.neg_mem hx),one_pow]
  convert val_mul_lt a₁ z using 2
  rw [δ]
  ring

omit h in
theorem flat_scale {G : V → ℂ} (hol : Degree p G) (bound : L.Bounded O G) (flat : N.Horizontal p G) (T : N.Frame) (hp : O.valuation p < 1) (k : ℕ) :
    N.Horizontal (k^2*p) (fun z => G (k • z)) := by
  intro v hv x hx
  have s := L.rational.nsmul_mem hx k
  have e := O.valuation.map_sub_lt (flat v hv _ s)
    (val_lt_mul (val_lt_mul hp (hv.G_nsmul T hx k)) (bound _ s))
  rw [δ,hol.D_rescale,Nat.cast_mul,Nat.cast_pow]
  convert val_mul_lt (val_nat O k) e using 2
  rw [δ]
  ring

end Sector

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Sector.flat_scale
