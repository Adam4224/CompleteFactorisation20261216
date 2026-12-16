module

public import BitGenusCMSeparation

@[expose] public section

/-! Simultaneous eigenvectors with distinct systems of eigenvalues give independent blocks. -/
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


theorem eigen_sum {K I X B : Type} [Field K] [AddCommGroup X] [Module K X]
    (T : B → Module.End K X) (ev : B → I → K)
    (sep : ∀ i j, (∀ b, ev b i = ev b j) → i = j)
    (s : Finset I) (g : I → X) (e : ∑ i ∈ s, g i = 0)
    (eig : ∀ b i, T b (g i) = ev b i • g i) : ∀ i ∈ s, g i = 0 := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i s hi ih =>
    have h (j : I) (hj : j ∈ s) : g j = 0 := by
      obtain ⟨b,ne⟩ : ∃ b, ev b j ≠ ev b i := by
        by_contra! a
        exact hi ((sep j i a) ▸ hj)
      let f (k) := (ev b k - ev b i) • g k
      have hz : ∑ k ∈ insert i s, f k = 0 := by
        simp only [f,sub_smul,Finset.sum_sub_distrib,← eig,← map_sum,← Finset.smul_sum,e,map_zero,
          smul_zero,sub_zero]
      rw [Finset.sum_insert hi,show f i = 0 by simp [f],zero_add] at hz
      have a (t k) : T t (f k) = ev t k • f k := by
        unfold f
        rw [map_smul,eig,smul_comm]
      exact (smul_eq_zero.mp (ih f hz a j hj)).resolve_left (sub_ne_zero.mpr ne)
    rw [Finset.sum_insert hi,Finset.sum_eq_zero h,add_zero] at e
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact e
    · exact h k hk

theorem eigen_blocks {K I J X B : Type} [Field K] [AddCommGroup X] [Module K X]
    [Fintype I] [Fintype J] (T : B → Module.End K X) (ev : B → I → K)
    (sep : ∀ i j, (∀ b, ev b i = ev b j) → i = j)
    (g : I → J → X) (eig : ∀ b i j, T b (g i j) = ev b i • g i j)
    (li : ∀ i, LinearIndependent K (g i)) :
    LinearIndependent K (fun p : I × J => g p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c e p
  rw [Fintype.sum_prod_type] at e
  have h := eigen_sum T ev sep _ _ e (by
    intro b i
    simp only [map_sum,map_smul,eig,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)
  exact Fintype.linearIndependent_iff.mp (li p.1) (fun j => c (p.1,j))
    (h p.1 (Finset.mem_univ _)) p.2

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.eigen_blocks
