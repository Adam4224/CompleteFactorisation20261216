module

public import BitGenusCMWeighted

@[expose] public section

/-! Apply uniqueness to the four coordinates successively. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 8500
open Real Periods

namespace Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic} (f : L.Section ε)

theorem G_comp (k : V → Four)
    (h : ∀ (g : ℂ → V), Differentiable ℂ g →
      ∀ i, Differentiable ℂ (fun v => k (g v) i)) (g : ℂ → V) (dg : Differentiable ℂ g) :
    Differentiable ℂ (fun v => (fun x => W (k x) * G f (k x)) (g v)) :=
  G_line f (k ∘ g) (h g dg)

def pull (k : V → Four) (hc : Continuous k)
    (h : ∀ (g : ℂ → V), Differentiable ℂ g →
      ∀ i, Differentiable ℂ (fun v => k (g v) i))
    (ha : ∀ (m : M) (v : V), W (k (v+L.ι m)) * G f (k (v+L.ι m)) =
      L.multiplier ε m v * (W (k v) * G f (k v))) : L.Section ε where
  val v := W (k v) * G f (k v)
  continuous := (G_continuous f).comp hc
  lines := G_comp f k h
  automorphic := ha

def slice (z : Four) (j : Fin 4) (hz : z j = 0) : L.Section ε := by
  refine pull f (fun v => z + Pi.single j v) ?_ ?_ ?_
  · apply continuous_pi
    intro i
    by_cases hi : i = j
    · subst i; simp; fun_prop
    · simp [hi]; exact continuous_const
  · intro u du i
    by_cases hi : i = j
    · subst i; simpa [hz] using du
    · simp [hi]
  · intro m v
    have e : z + Pi.single j (v+L.ι m) =
        z + Pi.single j v + (Pi.single j (L.ι m) : Four) := by
      funext i
      by_cases hi : i = j <;> simp [hi,add_assoc]
    rw [e,G_weighted]
    simp [hz]

theorem insert_coordinate {z : Four} {j : Fin 4} (hz : z j = 0) (v : V) (hf : f.val 0 ≠ 0) :
    G f (z + Pi.single j v) = G f z * (f.unitary v / f.val 0) := by
  obtain ⟨c,hc⟩ := (slice f z j hz).proportional f hf
  have h₀ := hc 0
  have h := hc v
  simp only [slice,pull,Pi.single_zero,add_zero] at h₀ h
  have hw := W_single z j v
  rw [hz,weight_zero,mul_one,zero_add] at hw
  rw [hw] at h
  rw [Section.unitary]
  field_simp [weight_ne,hf]
  apply mul_left_cancel₀ (W_ne z)
  linear_combination f.val 0 * h - f.val v * h₀

theorem partial_product (z : Four) (hf : f.val 0 ≠ 0) (I : Finset (Fin 4)) :
    G f (fun i => if i ∈ I then z i else 0) =
      G f 0 * ∏ i ∈ I, (f.unitary (z i) / f.val 0) := by
  induction I using Finset.induction_on with
  | empty => simp; rfl
  | @insert j I hj ih =>
    let w : Four := fun i => if i ∈ I then z i else 0
    have e : (fun i => if i ∈ insert j I then z i else 0) = w + Pi.single j (z j) := by
      funext i
      by_cases hi : i = j <;> simp [w,hi,hj]
    rw [e,insert_coordinate f (show w j = 0 by simp [w,hj]) _ hf,Finset.prod_insert hj]
    unfold w
    rw [ih]
    ring

theorem proportional (hf : f.val 0 ≠ 0) : ∃ c : ℂ, ∀ z, G f z = c * P f z := by
  refine ⟨G f 0 / f.val 0 ^ 4,fun z => ?_⟩
  have h := partial_product f z hf Finset.univ
  simp only [Finset.mem_univ,ite_true,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin] at h
  rw [h,P]
  ring

end Riemann
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Riemann.proportional
