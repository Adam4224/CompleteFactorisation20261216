module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Generic behavior of the cleared duplication and tripling expressions.
No nonsingularity hypothesis is needed. -/
noncomputable section
namespace BitCMGenericMaps
open Filter Polynomial
variable {k : Type*} [Field k]

def D (a b x : k) : k := ((x^2-a)^2-8*b*x)/(4*(x^3+a*x+b))

def T (a b x : k) : k :=
  ((D a b x * x - a)^2 - 4*b*(D a b x + x)) / ((D a b x - x)^2 * x)

theorem shift (s d : k) (ne : d ≠ 0) : Tendsto (fun x => s+d/(x-s)) cofinite cofinite := by
  apply Function.Injective.tendsto_cofinite
  intro x y eq
  have e : d/(x-s) = d/(y-s) := add_left_cancel eq
  rw [div_eq_mul_inv,div_eq_mul_inv] at e
  exact sub_left_inj.mp (inv_injective (mul_left_cancel₀ ne e))

private theorem ratio (f : k → k) (A B : Polynomial k) (lt : B.natDegree < A.natDegree)
    (eq : ∀ᶠ x in cofinite, f x * B.eval x = A.eval x) : Tendsto f cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro c
  have nz : A - C c * B ≠ 0 := by
    intro h
    exact lt.not_ge ((congrArg natDegree (sub_eq_zero.mp h)).trans_le (natDegree_C_mul_le c B))
  have avoid : ∀ᶠ x in cofinite, f x ≠ c := by
    filter_upwards [eq,eventually_eval_ne_zero_cofinite nz] with x hx hn
    intro hc
    apply hn
    rw [eval_sub,eval_mul,eval_C,← hx,hc,sub_self]
  have finite : (f ⁻¹' {c}).Finite := by
    simpa only [Set.preimage_singleton,not_not] using (eventually_cofinite.mp avoid)
  exact finite.to_subtype

private def N (a b : k) : Polynomial k := (X^2-C a)^2 - C (8*b)*X
private def B (a b : k) : Polynomial k := C 4 * (X^3+C a*X+C b)

private theorem identity (a b x : k) (four : (4:k) ≠ 0) (hx : x^3+a*x+b ≠ 0) :
    D a b x * (B a b).eval x = (N a b).eval x := by
  simp only [D,N,B,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  exact div_mul_cancel₀ _ (mul_ne_zero four hx)

set_option maxHeartbeats 1500000 in
theorem generic (a b : k) (two : (2:k) ≠ 0) (three : (3:k) ≠ 0) :
    (∀ᶠ x in cofinite, x^3 + a*x + b ≠ 0 ∧ D a b x ≠ x) ∧
    Tendsto (D a b) cofinite cofinite ∧ Tendsto (T a b) cofinite cofinite := by
  have four : (4:k) ≠ 0 := by
    rw [show (4:k) = 2*2 by ring]
    exact mul_ne_zero two two
  have cubic : ∀ᶠ x in cofinite, x^3 + a*x + b ≠ 0 := by
    have deg : (X^3+C a*X+C b).natDegree = 3 := by compute_degree!
    have nz := ne_zero_of_natDegree_gt (show 0 < (X^3+C a*X+C b).natDegree by omega)
    simpa only [eval_add,eval_mul,eval_C,eval_X,eval_pow] using eventually_eval_ne_zero_cofinite nz
  have deg : (N a b - X * B a b).natDegree = 4 := by
    unfold N B
    compute_degree!
  have good : ∀ᶠ x in cofinite, x^3 + a*x + b ≠ 0 ∧ D a b x ≠ x := by
    have nz := ne_zero_of_natDegree_gt (show 0 < (N a b - X * B a b).natDegree by omega)
    filter_upwards [cubic,eventually_eval_ne_zero_cofinite nz] with x hx hn
    refine ⟨hx,fun e => hn ?_⟩
    rw [eval_sub,eval_mul,eval_X,← identity a b x four hx,e,sub_self]
  refine ⟨good,ratio _ (N a b) (B a b) ?_ (cubic.mono (fun x hx => identity a b x four hx)),?_⟩
  · have dN : (N a b).natDegree = 4 := by unfold N; compute_degree!
    rw [dN]
    unfold B
    compute_degree!
  · let U := (N a b * X - C a * B a b)^2 - C (4*b) * (N a b + X*B a b) * B a b
    let V := (N a b - X*B a b)^2 * X
    apply ratio _ U V
    · have dU : U.natDegree = 10 := by unfold U N B; compute_degree!
      rw [dU]
      unfold V N B
      compute_degree!
    · filter_upwards [good,eventually_cofinite_ne (0:k)] with x hx xn
      have nonzero := mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hx.2)) xn
      have t : T a b x * ((D a b x - x)^2 * x) =
          (D a b x * x - a)^2 - 4*b*(D a b x + x) := div_mul_cancel₀ _ nonzero
      simp only [U,V,eval_mul,eval_sub,eval_add,eval_pow,eval_X,eval_C,← identity a b x four hx.1]
      calc
        _ = T a b x * ((D a b x - x)^2 * x) * ((B a b).eval x)^2 := by ring
        _ = _ := by rw [t]; ring

end BitCMGenericMaps
#print axioms BitCMGenericMaps.generic
#print axioms BitCMGenericMaps.shift
