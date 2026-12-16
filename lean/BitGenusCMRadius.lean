module

public import BitGenusCMHidden

@[expose] public section

/-! A finite maximum measures the displacement at level sixteen. It is independent of the lift. -/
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


namespace Normalized
variable (N : L.Normalized O)
def error16 (P : V → ℂ) (z : Q L) (t : Digits 4) :=
  O.valuation (N.wave 4 t z.val - P z.val ^ 8 * N.wave 4 t 0)

def radius (P : V → ℂ) (z : Q L) :=
  Finset.univ.sup' Finset.univ_nonempty (N.error16 P z)

theorem realize (P : V → ℂ) (z : Q L) : ∃ t, N.radius P z = N.error16 P z t := by
  obtain ⟨t,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (N.error16 P z)
  exact ⟨t,e⟩

theorem wave_le (P : V → ℂ) (z : Q L) (t : Digits 4) :
    N.error16 P z t ≤ N.radius P z :=
  Finset.le_sup' _ (Finset.mem_univ t)

variable {N}
namespace Frame
variable (T : N.Frame)
include T

theorem control16 (a : ℂ) (z : Q L) (lev : L.Level O 16 F) :
    ∃ t, O.valuation (F z.val - a * F 0) ≤
      O.valuation (N.wave 4 t z.val - a * N.wave 4 t 0) := by
  obtain ⟨c,hc,_,e⟩ := N.expansion (by decide : Even 4) (unit_four T.two) lev
  obtain ⟨t,ht⟩ := sum_control (O := O) c _ e z.val a
  exact ⟨t,ht.trans ((mul_le_mul_of_nonneg_right (hc t) zero_le).trans (one_mul _).le)⟩

theorem nearby (p : L.Level O 2 P) (u : P 0 = 1) (b : O.valuation (P z.val) = 1) :
    Vicinity N P z (N.radius P z) := by
  refine ⟨T,p,u,b,fun F lev => ?_⟩
  obtain ⟨t,ht⟩ := T.control16 (P z.val ^ 8) z lev
  exact ht.trans (N.wave_le P z t)

theorem congruent (p : L.Level O 2 P) {y : Q L} (e : L.proj z.val = L.proj y.val) :
    N.radius P z = N.radius P y := by
  have h (t) : N.error16 P z t = N.error16 P y t := by
    rw [← sub_eq_zero,← map_sub,L.proj_zero] at e
    obtain ⟨m,hm⟩ := e
    have q : z.val = y.val + L.ι m := by rw [hm]; abel
    have l := N.wave_level T.two (by decide : Even 4) t
    rw [error16,error16,q,l.law,p.law,mul_pow,← pow_mul,
      show (2:ℕ)*8 = 4^2 from rfl,mul_assoc (phase _ _ ^ _),← mul_sub,map_mul,map_pow,
      val_phase O (L.rational_period m) y.property,one_pow,one_mul]
  rw [radius,radius,funext h]

theorem start (p : L.Level O 2 P) (u : P 0 = 1) (hz : T.uniformize z = 0) :
    O.valuation (P z.val) = 1 ∧ N.radius P z < 1 := by
  obtain ⟨a,ha,e⟩ := T.hidden hz
  obtain ⟨c,hc,rfl⟩ := lift_scalar a
  have b (t) : O.valuation (N.wave 4 t z.val - c * N.wave 4 t 0) < 1 := by
    have l := (N.wave_level T.two (by decide : Even 4) t).bound
    have a := l _ z.property
    have d := l _ L.rational.zero_mem
    rw [← red_eq_zero (O.valuation.map_sub_le a (val_mul hc d)),red_sub a (val_mul hc d),
      red_mul hc d,e,sub_self]
  obtain ⟨t,ht⟩ := T.control16 c z (p.pow 8)
  have v := ht.trans_lt (b t)
  rw [u,one_pow,mul_one] at v
  have g := p.bound _ z.property
  have h : red O (P z.val ^ 8) = red O c := by
    rw [← sub_eq_zero,← red_sub (pow_bound g _) hc,red_eq_zero (O.valuation.map_sub_le (pow_bound g _) hc)]
    exact v
  refine ⟨le_antisymm g ?_,?_⟩
  · rw [← not_lt,← red_eq_zero g]
    intro d
    rw [red_pow g,d,zero_pow (by decide)] at h
    exact ha h.symm
  obtain ⟨i,hi⟩ := N.realize P z
  have l := (N.wave_level T.two (by decide : Even 4) i).bound
  have d := l _ L.rational.zero_mem
  have a := l _ z.property
  rw [hi,error16,← red_eq_zero (O.valuation.map_sub_le a (val_mul (pow_bound g _) d)),
    red_sub a (val_mul (pow_bound g _) d),red_mul (pow_bound g _) d,e,h,sub_self]
end Frame
end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.start
