module

public import BitGenusCMMultiplier

@[expose] public section

/-! Quasiperiodicity at level four and on the individual theta values. -/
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

namespace Normalized
variable (N : L.Normalized O)


theorem valQ_period (T : N.Frame) (x : Q L) (i : M) :
    N.valQ (x + L.period i) = red O (L.χ N.char i) * rho O (L.period i) x * N.valQ x :=
  N.value_period T.two x.property _

theorem valQ_twice (T : N.Frame) (x : Q L) (i : M) :
    N.valQ (x + (L.period i + L.period i)) = rho O (L.period i) x ^ 2 * N.valQ x := by
  rw [← per_add,N.valQ_period T,L.χ_twice,red_one,one_mul,per_add,rho_add,sq]

theorem rho_per (O : ValuationSubring ℂ) (L : Periods M) (i j : M) :
    rho O (L.period i) (L.period j) ^ 2 = 1 := by
  rw [sq,← rho_add']
  exact (congrArg (red O) (phase_even L i j)).trans (red_one _)

theorem coord_period (T : N.Frame) (x : Q L) (i : M) :
    N.coord (x + L.period i) = rho O (L.period i) x ^ 4 • N.coord x := by
  funext j
  rw [coord,Pi.smul_apply,smul_eq_mul,coord,
    show x+L.period i+(x+L.period i)+L.hpoint j =
      x+x+L.hpoint j+(L.period i+L.period i) by abel,
    N.valQ_twice T,neg_add,rho_add',rho_add',rho_add',mul_pow,
    show rho O (L.period i) (L.hpoint j)^2 = rho O (L.period i) (L.period j) by
      rw [sq,← rho_add',hp_twice],rho_neg' O _ (L.period i),rho_swap O (L.period i) (L.period j),
      inv_inv]
  linear_combination rho O (L.period j) (-x) * rho O (L.period i) x ^ 4 *
    N.valQ (x+x+L.hpoint j) * rho_per O L i j

variable {N}
namespace Frame
variable (T : N.Frame)

theorem per_zero (i : M) : T.uniformize (L.period i) = 0 := by
  rw [← map_zero T.uniformize,T.equivalent]
  exact ⟨_,pow_ne_zero 4 (rho_ne O (L.period i) (0:Q L)),
    by simpa only [zero_add] using N.coord_period T 0 i⟩

theorem descends (x y : Q L) (e : L.proj x.val = L.proj y.val) :
    T.uniformize x = T.uniformize y := by
  rw [← sub_eq_zero,← map_sub,L.proj_zero] at e
  obtain ⟨m,hm⟩ := e
  rw [← sub_eq_zero,← map_sub,show x-y = L.period m from Subtype.ext hm.symm,T.per_zero]
end Frame

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.descends
