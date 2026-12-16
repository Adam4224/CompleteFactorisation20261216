module

public import BitGenusCMGradient

@[expose] public section

/-! Sums, pullbacks and Wronskians of unitary sections. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

theorem D_sum {I : Type} [Fintype I] (c : I → ℂ) (H : I → V → ℂ)
    (h : ∀ i, Degree n (H i)) (v z : V) :
    D n (fun x => ∑ i, c i * H i x) v z = ∑ i, c i * D n (H i) v z := by
  have e (x) : weighted n (shift n z (fun y => ∑ i, c i * H i y)) x =
      ∑ i, c i * weighted n (shift n z (H i)) x := by
    simp only [weighted,shift,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [D,funext e,dir]
  apply HasDerivAt.deriv
  exact HasDerivAt.fun_sum fun i _ => (Entire.has ((h i).shifted z) v 0).const_mul _

theorem Degree.D_odd (h : Degree n F) (sym : ∀ z, F (-z) = F z) (v z : V) :
    D n F v (-z) = -D n F v z := by
  have e (x) : weighted n (shift n (-z) F) x = weighted n (shift n z F) (-x) := by
    rw [weighted,weighted,weight,weight,inner_neg_left,inner_neg_right,neg_neg,
      shift,shift,phase_neg,neg_neg,phase_neg',inv_inv,← sym (x + -z),neg_add,neg_neg]
  have g := h.has v (-z)
  simp only [e,← smul_neg] at g
  rw [show -D n F v z = D n F (-v) z by simpa using (h.D_smul (-1) v z).symm]
  exact g.unique (h.has _ _)

theorem Similitude.weight (S : L.Similitude m) (x : V) :
    BitGenusCM.weight (S.A x) = BitGenusCM.weight x ^ m := by
  rw [BitGenusCM.weight,BitGenusCM.weight,S.scale,← Complex.exp_nat_mul]
  congr 1
  ring

theorem Degree.pull (h : Degree n F) (S : L.Similitude m) :
    Degree (m*n) (fun z => F (S.A z)) := by
  have d : Differentiable ℂ S.A := (LinearMap.toContinuousLinearMap S.A).differentiable
  rw [Degree,show weighted (m*n) (fun z => F (S.A z)) = fun z => weighted n F (S.A z) by
    funext z; rw [weighted,weighted,S.weight,pow_mul]]
  exact Entire.comp h d

theorem Level.pull (h : L.Level O n F) (S : L.Similitude m) :
    L.Level O (m*n) (fun z => F (S.A z)) := by
  refine ⟨h.hol.pull S,fun b z => ?_,fun _ hz => h.bound _ (linear_rat _ S.period hz)⟩
  obtain ⟨a,ha⟩ := S.period b
  rw [map_add,ha,h.law,← ha,S.phase_scale,pow_mul]

theorem Degree.D_pull (h : Degree n F) (S : L.Similitude m) (v z : V) :
    D (m*n) (fun y => F (S.A y)) v z = D n F (S.A v) (S.A z) := by
  have e (x) : weighted (m*n) (shift (m*n) z (fun y => F (S.A y))) x =
      weighted n (shift n (S.A z) F) (S.A x) := by
    rw [weighted,weighted,shift,shift,S.weight,← map_neg,S.phase_scale,map_add,pow_mul,pow_mul]
  have g := (h.pull S).has v z
  simp only [e,map_smul] at g
  exact g.unique (h.has _ _)

def bracket (n : ℕ) (v : V) (F G : V → ℂ) (z : V) :=
  D n F v z * G z - F z * D n G v z

theorem Degree.connection (h : Degree n F) (v z : V) :
    weight z ^ n * D n F v z =
      dir (weighted n F) v z - (n:ℂ) * π * inner ℂ z v * weighted n F z := by
  have e : HasDerivAt (fun t : ℂ => kernel (-z) (t • v)) (-(π:ℂ) * inner ℂ z v * kernel (-z) 0) 0 := by
    have a := (((hasDerivAt_id' (0:ℂ)).mul_const (inner ℂ (-z) v)).sub_const
      (inner ℂ (-z) (-z) / 2)).const_mul (π:ℂ)
    simp only [kernel,inner_smul_right,inner_zero_right,inner_neg_left,inner_neg_right,neg_neg]
    simp only [inner_neg_left,inner_neg_right,neg_neg,one_mul] at a
    convert a.cexp using 1
    ring_nf
  have d := h.has v z
  simp only [shift_weight,add_comm _ z] at d
  have a := (e.pow n).mul (Entire.has h v z)
  have u := d.unique a
  simp only [Pi.pow_apply,zero_smul,add_zero] at u
  have q : weight z * kernel (-z) 0 = 1 := by
    rw [weight,kernel,inner_zero_right,inner_neg_left,inner_neg_right,neg_neg,← Complex.exp_add,
      show (π:ℂ)/2 * inner ℂ z z + π * (0 - inner ℂ z z / 2) = 0 by ring,Complex.exp_zero]
  rw [u]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ (kernel _ _),pow_succ (weight _)]
    have r := congrArg (· ^ n) q
    rw [mul_pow,one_pow] at r
    linear_combination (dir (weighted (n+1) F) v z - (↑(n+1:ℕ):ℂ) * π * inner ℂ z v *
      weighted (n+1) F z) * (weight z * kernel (-z) 0 * r + q)

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Degree.connection
