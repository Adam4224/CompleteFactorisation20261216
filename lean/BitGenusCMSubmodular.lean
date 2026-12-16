module

public import BitGenusCMRectSplit

@[expose] public section

/-! An exact dimension inequality via the kernel of multiplication by the two pencil factors. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rect
variable {X K : Type} [Field K] (r s : X → K) {n m i j : ℕ}


theorem submodular [Infinite K] (low : h r s (n+1) (m+1) < (n+2)*(m+2)) :
    h r s (n+1) (m+1) + h r s n m ≤ h r s n (m+1) + h r s (n+1) m := by
  obtain ⟨a,b,v⟩ := split r s low
  let p := r - fun _ => a
  let q := s - fun _ => b
  let M := B r s n (m+1)
  let N := B r s (n+1) m
  let L := ((mul p).comp M.subtype).coprod ((mul q).comp N.subtype)
  have g : B r s (n+1) (m+1) ≤ LinearMap.range L := by
    intro x hx
    obtain ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (v hx)
    exact ⟨(⟨y,hy⟩,⟨z,hz⟩),rfl⟩
  obtain ⟨⟨u,w⟩,hw⟩ := g (show (1:X → K) ∈ B r s (n+1) (m+1) by
    simpa using mon r s (Nat.zero_le (n+1)) (Nat.zero_le (m+1)))
  change p*u.val+q*w.val = 1 at hw
  let T : B r s n m →ₗ[K] LinearMap.ker L := {
    toFun x := ⟨(⟨q*x.val,(move r s a b x.property).2⟩,
      ⟨-(p*x.val),N.neg_mem (move r s a b x.property).1⟩),by
        change p*(q*x.val)+q*(-(p*x.val)) = 0
        ring⟩
    map_add' x y := Subtype.ext (Prod.ext (Subtype.ext (mul_add q x.val y.val))
      (Subtype.ext (by change -(p*(x.val+y.val)) = _;rw [mul_add,neg_add];rfl)))
    map_smul' c x := Subtype.ext (Prod.ext (Subtype.ext (mul_smul_comm c q x.val))
      (Subtype.ext (by change -(p*(c • x.val)) = c • -(p*x.val);rw [mul_smul_comm,smul_neg]))) }
  have inj : Function.Injective T := by
    intro x y e
    have u₁ : q*x.val = q*y.val := congrArg (fun z : LinearMap.ker L => z.val.1.val) e
    have u₂ : p*x.val = p*y.val := neg_injective
      (congrArg (fun z : LinearMap.ker L => z.val.2.val) e)
    apply Subtype.ext
    rw [← one_mul x.val,← one_mul y.val,← hw]
    linear_combination w.val*u₁ + u.val*u₂
  have e := L.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at e
  exact (Nat.add_le_add (Submodule.finrank_mono g) (LinearMap.finrank_le_finrank_of_injective inj)).trans e.le
end Rect
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Rect.submodular
