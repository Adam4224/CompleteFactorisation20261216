module

public import BitGenusThetaPencil
public import BitGenusLineComplete

@[expose] public section

/-! Descent of the secant ratio by one common rescaling. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusThetaSections
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K X : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]

theorem equivariant_ratio (F : X → X) (m d : X → K) (u v : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ x, ∃ l : K, l ≠ 0 ∧ m (F x) = l * u * (m x)^p ∧ d (F x) = l * v * (d x)^p) :
    ∃ c : K, c ≠ 0 ∧ Function.Semiconj
      (fun x => (project m d x).map (c * ·)) F (powerLine p K) := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (u/v) (show 0 < p-1 by omega)
  have pow : c^p = c * (u/v) := by
    calc
      _ = c^(p-1+1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [pow_succ,hc,mul_comm]
  have cn : c ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by omega)] at hc
    exact div_ne_zero hu hv hc.symm
  refine ⟨c,cn,fun x => ?_⟩
  obtain ⟨l,hl,e,f⟩ := h x
  have zero : d (F x) = 0 ↔ d x = 0 := by
    rw [f,mul_eq_zero,or_iff_right (mul_ne_zero hl hv),pow_eq_zero_iff (by omega)]
  by_cases dx : d x = 0
  · simp [project,zero,dx,powerLine]
  simp only [project,ite_eq_right (mt zero.mp dx),ite_eq_right dx,powerLine,Option.map_some,
    Option.some.injEq,mul_pow,div_pow,pow]
  rw [e,f]
  rw [mul_assoc l,mul_assoc l,mul_div_mul_left _ _ hl,mul_div_mul_comm]
  ring

end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.equivariant_ratio
