module

public import BitGenusCMUniformSlope

@[expose] public section

/-! Each separated coincidence forces another unit of diagonal growth. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rect
variable {X K : Type} [Field K] (r s : X → K) {n m i j : ℕ}


def Cancel := ∀ n, ∀ f ∈ B r s n n, (r-s)*f = 0 → f = 0

theorem lower (can : Cancel r s) {k} (x : Fin k → X)
    (inj : Function.Injective (r ∘ x)) (e : ∀ i, r (x i) = s (x i)) (n : ℕ) :
    k*n ≤ h r s (k+n) (k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let l := k+n
    let M := B r s l l
    let N := B r s (l+1) (l+1)
    let L : (M × (Fin k → K)) →ₗ[K] (X → K) := {
      toFun y := (r-s)*y.1.val + ∑ i, y.2 i • r^i.val
      map_add' a b := by
        simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib]
        abel
      map_smul' c a := by simp [smul_add,Finset.smul_sum,smul_smul] }
    have sub : LinearMap.range L ≤ N := by
      rintro _ ⟨⟨f,c⟩,rfl⟩
      have a := move r s 0 0 f.property
      simp only [show (fun _ : X => (0:K)) = 0 from rfl,sub_zero] at a
      change (r-s)*f.val + ∑ i, c i • r^i.val ∈ N
      rw [sub_mul]
      apply N.add_mem (N.sub_mem (mono r s le_rfl (Nat.le_succ _) a.1) (mono r s (Nat.le_succ _) le_rfl a.2))
      apply N.sum_mem
      intro i _
      apply N.smul_mem
      simpa using mon r s (show i.val ≤ l+1 by unfold l;omega) (Nat.zero_le (l+1))
    have u : Function.Injective L := by
      apply (injective_iff_map_eq_zero L).mpr
      rintro ⟨f,c⟩ t
      change (r-s)*f.val + ∑ i, c i • r^i.val = 0 at t
      have a : c = 0 := funext (vand _ inj c (fun i => by
        simpa [Finset.sum_apply,e,Function.comp] using congrFun t (x i)))
      subst c
      simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero] at t
      exact Prod.ext (Subtype.ext (can _ _ f.property t)) rfl
    have v := (LinearEquiv.ofInjective L u).finrank_eq.le.trans (Submodule.finrank_mono sub)
    rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin] at v
    rw [Nat.mul_succ]
    exact (Nat.add_le_add_right ih k).trans v

theorem bound [Infinite K] (can : Cancel r s) {k} (x : Fin k → X)
    (inj : Function.Injective (r ∘ x)) (e : ∀ i, r (x i) = s (x i))
    {c d : ℕ} (lr : ∀ n m, h r s n m ≤ c*(n+d*m+1))
    (rl : ∀ n m, h r s n m ≤ c*(m+d*n+1)) : k ≤ 2*c := by
  obtain ⟨b,u⟩ := uniform r s lr rl
  by_contra! t
  let n := 2*c*k+b+1
  have w := (lower r s can x inj e n).trans (u _ (by unfold n;omega))
  have z := Nat.mul_le_mul_right n t
  unfold n at *
  nlinarith
end Rect
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Rect.bound
