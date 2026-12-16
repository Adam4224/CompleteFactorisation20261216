module

public import BitGenusCMTests

@[expose] public section

/-! Every rational displacement is the sum of two points with unit theta value. -/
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

variable {O : ValuationSubring ℂ}

namespace Normalized
variable (N : L.Normalized O)


structure Split (z : V) where
  a : V
  b : V
  ha : a ∈ L.rational
  hb : b ∈ L.rational
  ua : N.mag a = 1
  ub : N.mag b = 1
  sum : a+b=z

theorem split_exists (h₂ : O.valuation 2 = 1) (all : ∀ x ∈ L.rational, N.good x)
    {z : V} (hz : z ∈ L.rational) : Nonempty (N.Split z) := by
  have hx := L.rational_half hz
  obtain ⟨m,hm⟩ := N.attain (half z)
  have u := hm.symm.trans ((N.size_one h₂ hx).mpr (all _ hx))
  have ha := L.rational_half (L.rational_period m)
  refine ⟨half z + half (L.ι m),half z - half (L.ι m),L.rational.add_mem hx ha,
    L.rational.sub_mem hx ha,u,?_,by rw [add_add_sub_cancel,twice_half]⟩
  rw [N.mag_eq (L.rational.sub_mem hx ha) (y := half z + half (L.ι m)) ?_]
  · exact u
  rw [eq_comm,← sub_eq_zero,← map_sub,show half z + half (L.ι m) - (half z - half (L.ι m)) =
    half (L.ι m)+half (L.ι m) by abel,twice_half,proj_period]

def slope (v x : V) := N.d v x / N.f.unitary x

theorem slope_neg (v x : V) : N.slope v (-x) = -N.slope v x := by
  rw [slope,d_neg,N.symmetric,neg_div,slope]

theorem u_ne {a : V} (ha : N.mag a = 1) : N.f.unitary a ≠ 0 := by
  intro e
  rw [mag,e,map_zero] at ha
  exact zero_ne_one ha

theorem d_eq {a : V} (ha : N.mag a = 1) (v : V) :
    N.d v a = N.f.unitary a * N.slope v a := by
  rw [slope,mul_div_cancel₀ _ (N.u_ne ha)]

variable {N} {x y : V}

namespace Split
variable (A : N.Split x)

def func := N.twin A.a A.b

def log (v : V) := N.slope v A.a + N.slope v A.b

def opp : N.Split (-x) where
  a := -A.a
  b := -A.b
  ha := L.rational.neg_mem A.ha
  hb := L.rational.neg_mem A.hb
  ua := (N.mag_neg _).trans A.ua
  ub := (N.mag_neg _).trans A.ub
  sum := by rw [← neg_add,A.sum]

theorem log_opp (v : V) : A.opp.log v = -A.log v := by
  simp only [log,opp,slope_neg,neg_add]

theorem unit : O.valuation (A.func 0) = 1 := by
  rw [func,twin_zero,map_mul]
  exact (congrArg₂ (· * ·) A.ua A.ub).trans (one_mul _)

theorem twist (h₂ : O.valuation 2 = 1) : L.Twisted O 2 x A.func := by
  have h := N.twisted h₂ A.ha A.hb
  rw [A.sum] at h
  exact h

theorem grad (v : V) : D 2 A.func v 0 = A.func 0 * A.log v := by
  rw [func,twin_grad,twin_zero,log,N.d_eq A.ua,N.d_eq A.ub]
  ring
end Split

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Split.grad
