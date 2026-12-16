module

public import BitGenusCMCalculus

@[expose] public section

/-! Wronskians have twice the level. The nonholomorphic terms of
the connection cancel, and translation multiplies both factors alike. -/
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
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

theorem Entire.sub (h : Entire F) (g : Entire G) : Entire (fun z => F z - G z) :=
  ⟨h.continuous.sub g.continuous,fun a da => (h.line a da).sub (g.line a da)⟩

theorem Degree.wronskian (h : Degree n F) (g : Degree n G) (v : V) :
    Degree (n+n) (bracket n v F G) := by
  have e (z) : weighted (n+n) (bracket n v F G) z =
      dir (weighted n F) v z * weighted n G z - weighted n F z * dir (weighted n G) v z := by
    rw [weighted,pow_add,bracket]
    have a := h.connection v z
    have b := g.connection v z
    unfold weighted at a b ⊢
    linear_combination weight z ^ n * (G z * a - F z * b)
  rw [Degree,funext e]
  exact ((Entire.direction h v).mul g).sub (Entire.mul h (Entire.direction g v))

theorem Law.shift_eq (h : L.Law n F) (m : M) : shift n (L.ι m) F = F := by
  funext z
  rw [shift,h,phase_neg',inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ (phase_ne _ _))]

theorem Law.differential (h : L.Law n F) (g : Degree n F) (v : V) : L.Law n (D n F v) := by
  intro m z
  have e := g.D_translate (L.ι m) v z
  rw [h.shift_eq,phase_neg',inv_pow] at e
  rw [e,mul_inv_cancel_left₀ (pow_ne_zero _ (phase_ne _ _))]

theorem Level.bracket_law (h : L.Level O n F) (g : L.Level O n G) (v : V) :
    L.Law (n+n) (bracket n v F G) := by
  intro m z
  rw [bracket,bracket,h.law.differential h.hol,g.law.differential g.hol,h.law,g.law,pow_add]
  ring

theorem Degree.D_const (h : Degree n F) (c : ℂ) (v x : V) :
    D n (fun z => c * F z) v x = c * D n F v x := by
  have e (y) : weighted n (shift n x (fun z => c * F z)) y = c * weighted n (shift n x F) y := by
    rw [weighted,shift,weighted,shift]; ring
  rw [D,funext e,dir_const _ _ _ _ (h.shifted _),D]

theorem theta_period (f : L.Section ε) (m : M) (x v : V) :
    D 1 f.unitary v (x+L.ι m) = L.χ ε m * phase (L.ι m) x * D 1 f.unitary v x := by
  have h := (degree_one f).D_translate (L.ι m) v x
  have e : shift 1 (L.ι m) f.unitary = fun z => L.χ ε m * f.unitary z := by
    funext z
    rw [shift,pow_one,← Similitude.τ_unitary]
    rfl
  rw [e,(degree_one f).D_const,pow_one,phase_neg'] at h
  rw [mul_assoc,mul_left_comm,h,mul_inv_cancel_left₀ (phase_ne _ _)]

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Degree.wronskian
