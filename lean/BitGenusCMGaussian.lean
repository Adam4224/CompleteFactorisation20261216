module

public import BitGenusCMCharacteristic
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-! A Gaussian Poincaré series on the full period lattice. We use the
standard Hermitian metric in the scaled CM coordinates. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace Periods
variable {M : Type} [AddCommGroup M] (L : Periods M)

open Filter Real
open scoped Topology

theorem gaussian_bound {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Real.exp (-(c*r^2)) ≤ (6/c^3) * (r⁻¹)^6 := by
  have h := Real.pow_div_factorial_le_exp (c*r^2) (by positivity) 3
  rw [Real.exp_neg]
  refine (one_div_le_one_div_of_le (by positivity) h |>.trans_eq ?_) |>.trans' (one_div _).symm.le
  norm_num [Nat.factorial]
  field_simp

theorem summable_gaussian {c : ℝ} (hc : 0 < c) :
    Summable (fun x : M => Real.exp (-(c * ‖L.ι x‖^2))) := by
  have rank : Module.finrank ℤ L.lattice = 4 := by rw [ZLattice.rank ℝ,rank_four]
  have h := (ZLattice.summable_norm_pow_inv L.lattice 6 (by omega)).comp_injective
    L.latticeEquiv.injective
  apply Summable.of_norm_bounded_eventually (h.mul_left (6/c^3))
  filter_upwards [eventually_cofinite_ne (0 : M)] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact gaussian_bound hc (norm_pos_iff.mpr (fun e => hx (L.injective (e.trans (map_zero _).symm))))

def kernel (u z : V) := Complex.exp ((π:ℂ) * (inner ℂ u z - inner ℂ u u / 2))

theorem norm_kernel (u z : V) :
    ‖kernel u z‖ = Real.exp (π * ((inner ℂ u z).re - ‖u‖^2 / 2)) := by
  rw [kernel,Complex.norm_exp,Complex.re_ofReal_mul,Complex.sub_re,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow,Complex.div_ofNat_re]

theorem majorant (u z : V) {r : ℝ} (hr : ‖z‖ ≤ r) :
    ‖kernel u z‖ ≤ Real.exp (π*r^2) * Real.exp (-(π/4 * ‖u‖^2)) := by
  rw [norm_kernel,← Real.exp_add,Real.exp_le_exp]
  have h := (Complex.re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) u z).trans
    (mul_le_mul_of_nonneg_left hr (norm_nonneg u)))
  have e : (inner ℂ u z).re - ‖u‖^2 / 2 ≤ r^2 - ‖u‖^2 / 4 := by
    nlinarith only [h,sq_nonneg (r - ‖u‖/2)]
  linarith only [mul_le_mul_of_nonneg_left e Real.pi_pos.le]

def major (r : ℝ) (x : M) := Real.exp (π*r^2) * Real.exp (-(π/4 * ‖L.ι x‖^2))

theorem summable_major (r : ℝ) : Summable (L.major r) :=
  (L.summable_gaussian (c := π/4) (by positivity)).mul_left _

def term (ε : Characteristic) (x : M) (z : V) := L.χ ε x * kernel (L.ι x) z

theorem term_bound (ε : Characteristic) (x : M) (z : V) {r : ℝ} (hr : ‖z‖ ≤ r) :
    ‖L.term ε x z‖ ≤ L.major r x := by
  rw [term,norm_mul,χ_norm,one_mul]
  exact majorant _ _ hr

theorem term_summable (ε : Characteristic) (z : V) :
    Summable (fun x => L.term ε x z) :=
  Summable.of_norm_bounded (L.summable_major ‖z‖) (fun x => L.term_bound ε x z le_rfl)

def theta (ε : Characteristic) (z : V) := ∑' x, L.term ε x z

theorem term_entire (ε : Characteristic) (x : M) :
    Differentiable ℂ (L.term ε x) := by
  have h := (innerSL ℂ (L.ι x)).differentiable
  exact (((h.sub_const (inner ℂ (L.ι x) (L.ι x) / 2)).const_mul (π:ℂ)).cexp).const_mul (L.χ ε x)

theorem theta_continuous (ε : Characteristic) : Continuous (L.theta ε) := by
  rw [continuous_iff_continuousAt]
  intro z
  let r := ‖z‖ + 1
  have e : ContinuousOn (L.theta ε) (Metric.ball 0 r) :=
    continuousOn_tsum (f := L.term ε) (fun x => (L.term_entire ε x).continuous.continuousOn)
      (L.summable_major r) (fun x w hw => L.term_bound ε x w (by simpa using
        (Metric.mem_ball.mp hw).le))
  apply e.continuousAt (Metric.isOpen_ball.mem_nhds _)
  simp [r]

theorem theta_line (ε : Characteristic) (f : ℂ → V) (df : Differentiable ℂ f) :
    Differentiable ℂ (fun w => L.theta ε (f w)) := by
  intro w
  let r := ‖f w‖+1
  let U := f ⁻¹' Metric.ball (0:V) r
  have o : IsOpen U := Metric.isOpen_ball.preimage df.continuous
  have inU : w ∈ U := by simp [U,r]
  refine (Complex.differentiableOn_tsum_of_summable_norm (F := fun x w => L.term ε x (f w))
    (L.summable_major r) (fun x => ((L.term_entire ε x).comp df).differentiableOn) o
    ?_).differentiableAt (o.mem_nhds inU)
  intro x v hv
  exact L.term_bound ε x _ (by simpa using (Metric.mem_ball.mp (show f v ∈ Metric.ball (0:V) r from hv)).le)

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.theta_line
