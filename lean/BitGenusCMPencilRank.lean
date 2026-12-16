module

public import BitGenusCMPencil

@[expose] public section

/-! A linear bidegree bound by interpolation on the source of a pair of pencils. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rect
variable {X K : Type} [Field K] (r s : X → K) {n m i j : ℕ}

variable {I G : Type} [AddCommGroup G] {W : G → I → K} {D : Model W}
variable {d e : ℕ} {Y : X → D.Carrier}


open HomRing Filtered
variable {r s}
theorem size [Infinite K] (g : D.Regular) (bd : Bounded W) {F} (p : Form 1 F)
    {z} (nz : F (W z) ≠ 0) (sub : ∀ x, F (D.vec (Y x)) = 0)
    (a : Ratio D Y r d) (b : Ratio D Y s e) (n m) :
    h r s n m ≤ 1024*(d*n+e*m+1) := by
  obtain ⟨w,u,t⟩ := ratio_box a b n m
  let v := Module.finBasis K (B r s n m)
  have l := v.linearIndependent.map' (B r s n m).subtype (Submodule.ker_subtype _)
  obtain ⟨J,inst,x,c,q,hx⟩ := Periods.interpolation l
  let U := Set.range (Y ∘ x)
  have f : U.Finite := Set.finite_range _
  obtain ⟨H,o,j⟩ := Model.avoid f.toFinset
  have h (i : J) : ∃ P, Form (d*n+e*m+1) P ∧
      ∀ k, P (D.vec (Y (x k))) = (if i = k then 1 else 0) * w (x k) * H (D.vec (Y (x k))) := by
    let y := ∑ l, c i l • v l
    obtain ⟨P,r,g⟩ := t _ y.property
    refine ⟨_,r.mul o,fun k => ?_⟩
    rw [g,Pi.mul_apply,← hx]
    simp [y,Finset.sum_apply]
  choose P r e using h
  apply linear_section g bd p nz f (by rintro _ ⟨k,rfl⟩;exact sub _) (by omega)
  refine ⟨J,inst,P,by rw [← q,Fintype.card_fin];rfl,r,?_⟩
  intro a ha i
  have k := ha _ (show Y (x i) ∈ U from ⟨i,rfl⟩)
  have ne := j _ (f.mem_toFinset.mpr (show Y (x i) ∈ U from ⟨i,rfl⟩))
  simp only [e,ite_mul,zero_mul,one_mul,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at k
  simpa [e,u,ne] using k
end Rect
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Rect.size
