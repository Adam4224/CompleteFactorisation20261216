module

public import BitGenusCMGram

@[expose] public section

/-! The joint addition and subtraction formulas as biquadratic polynomials. -/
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


abbrev Vec (M : Type) (O : ValuationSubring ℂ) := M → κ O

def _root_.BitGenusCM.Periods.quad (L : Periods M) (i j : M) (t : Orbit) (X : Vec M O) :=
  X (i - L.rep t) * X (j + L.rep t)

def _root_.BitGenusCM.Periods.originPair (L : Periods M) (i j : M) := mid (L.hpoint i + L.hpoint j)

theorem quad_eq (i j : M) (t : Orbit) (x : Q L) :
    L.quad i j t (N.coord x) = rho O (L.period (i+j)) (-x) *
      N.pair (x+x+L.originPair i j) (row (L.originPair i (-j)) t) := by
  have e (a b : Q L) : N.pair a b = N.valQ (a+b) * N.valQ (a-b) := rfl
  have d : L.hpoint (-j) = -L.hpoint j := by simpa using L.hp_sub 0 j
  rw [quad,coord,coord,mul_mul_mul_comm,← rho_add,← L.per_add,
    show i - L.rep t + (j + L.rep t) = i+j by abel,e,row,originPair,originPair,d,
    ← sub_eq_add_neg,mid_add,mid_sub,hp_sub,hp_add]
  rw [show x+x+(mid (L.hpoint i)+mid (L.hpoint j)) +
      (mid (L.hpoint i)-mid (L.hpoint j)-L.hpoint (L.rep t)) =
      x+x+(mid (L.hpoint i)+mid (L.hpoint i)-L.hpoint (L.rep t)) by abel,
    show x+x+(mid (L.hpoint i)+mid (L.hpoint j)) -
      (mid (L.hpoint i)-mid (L.hpoint j)-L.hpoint (L.rep t)) =
      x+x+(mid (L.hpoint j)+mid (L.hpoint j)+L.hpoint (L.rep t)) by abel,
    twice_mid,twice_mid]

variable {N}
namespace Frame
variable (T : N.Frame)

def coeff (i j : M) := (expansion_pair T (L.originPair i (-j)) (L.originPair i j)).choose

def form (X Y : Vec M O) (i j : M) :=
  ∑ s, ∑ t, T.coeff i j s t * L.quad i j s X * L.quad i (-j) t Y

theorem form_eval (x y : Q L) (i j : M) :
    T.form (N.coord x) (N.coord y) i j = N.coord (x+y) i * N.coord (x-y) j := by
  have d : L.hpoint (-j) = -L.hpoint j := by simpa using L.hp_sub 0 j
  have e : L.originPair i (-j) = mid (L.hpoint i - L.hpoint j) := by
    rw [originPair,d,sub_eq_add_neg]
  have a := (expansion_pair T (L.originPair i (-j)) (L.originPair i j)).choose_spec
    (x+x+L.originPair i j) (y+y+L.originPair i (-j))
  have h : rho O (L.period (i+ -j)) (-y) = rho O (L.period (j-i)) y := by
    rw [← sub_eq_add_neg,← neg_sub j i,show L.period (-(j-i)) = -L.period (j-i) from
      Subtype.ext (map_neg _ _),rho_neg,rho_neg',inv_inv]
  rw [coord_cross,← e,show mid (L.hpoint i + L.hpoint j) = L.originPair i j from rfl,
    a,form,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [N.quad_eq,N.quad_eq,neg_neg,h]
  unfold coeff
  ring

theorem form_scale (a b : κ O) (X Y : Vec M O) (i j : M) :
    T.form (a • X) (b • Y) i j = (a^2*b^2) * T.form X Y i j := by
  simp only [form,quad,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end Frame

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.form_eval
