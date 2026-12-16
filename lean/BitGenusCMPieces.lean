module

public import BitGenusCMSurfaceDimension

@[expose] public section

/-! Every element of the cone algebra is a finite sum of homogeneous sections. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K]

variable {W : G → I → K} {d e : ℕ} {f g : G → K}

open Polynomial
namespace HomRing


theorem bound (r : ring W) : ∃ n, ∀ x, (r.val x).natDegree < n := by
  obtain ⟨r,h⟩ := r
  change ∃ n, ∀ x, (r x).natDegree < n
  induction h using Algebra.adjoin_induction with
  | mem _ t =>
    obtain ⟨i,rfl⟩ := t
    exact ⟨2,fun x => lt_of_le_of_lt natDegree_mul_le (by simp)⟩
  | algebraMap a => exact ⟨1,fun x => by change (C a).natDegree < 1; simp⟩
  | add _ _ _ _ u v =>
    obtain ⟨a,h⟩ := u
    obtain ⟨b,e⟩ := v
    exact ⟨a+b,fun x => lt_of_le_of_lt (natDegree_add_le _ _) (by have := h x; have := e x;omega)⟩
  | mul _ _ _ _ u v =>
    obtain ⟨a,h⟩ := u
    obtain ⟨b,e⟩ := v
    exact ⟨a+b,fun x => lt_of_le_of_lt natDegree_mul_le (Nat.add_lt_add (h x) (e x))⟩

def part (r : ring W) (i : ℕ) := (coeff_rep r i).choose

theorem part_form (r : ring W) (i : ℕ) : Form i (part r i) := (coeff_rep r i).choose_spec.1

theorem pieces (r : ring W) : ∃ n, r = ∑ i ∈ Finset.range n, lift W (part_form r i) := by
  obtain ⟨n,h⟩ := bound r
  refine ⟨n,Subtype.ext ?_⟩
  funext x
  change _ = (ring W).val (∑ i ∈ Finset.range n, lift W (part_form r i)) x
  rw [map_sum,Finset.sum_apply]
  change r.val x = ∑ i ∈ Finset.range n, C (part r i (W x)) * X^i
  have t (i) : part r i (W x) = (r.val x).coeff i := ((coeff_rep r i).choose_spec.2 x).symm
  simp_rw [t]
  exact (as_sum_range_C_mul_X_pow' _ (h x))

theorem series (r : ring W) (z : I → K) {n : ℕ} (e : r = ∑ i ∈ Finset.range n, lift W (part_form r i)) :
    ∃ p : K[X], (∀ a (φ : ring W →ₐ[K] K), atPoint φ = a • z → φ r = eval a p) ∧
      (∀ i, p.coeff i = if i < n then part r i z else 0) := by
  refine ⟨∑ i ∈ Finset.range n, C (part r i z) * X^i,fun a φ h => ?_,fun i => ?_⟩
  · conv_lhs => rw [e,map_sum]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_form,h,(part_form r i).scale,eval_mul,eval_C,eval_pow,eval_X,mul_comm]
  · simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_range]
end HomRing

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.series
