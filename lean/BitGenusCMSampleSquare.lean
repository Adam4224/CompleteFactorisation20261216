module

public import BitGenusCMSampleBound

@[expose] public section

/-! A two-variable evaluation bound for sums of points from a curve. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8000
variable {X Y Z I J L K : Type} [Field K] {d e n m : ℕ}
variable {U : X → I → K} {V : X → J → K} {W : X → L → K}

def square (U : X → I → K) : X × X → I × I → K :=
  tensor (fun p => U p.1) (fun p => U p.2)

theorem Capacity.square (h : Capacity U d n) : Capacity (Projective.square U) d (n*n) := by
  obtain ⟨s,b,t⟩ := h.detect
  suffices Detects (Projective.square U) d (s ×ˢ s) from this.capacity.mono
    (by rw [Finset.card_product]; exact Nat.mul_le_mul b b)
  intro f r z p
  obtain ⟨P,a,e⟩ := r
  rw [funext e] at z ⊢
  have slices {k : ℕ} {Q : (I × I → K) → K} (u : Form k Q) (x : X) :
      Rep U k (fun y => Q (Projective.square U (x,y))) ∧
      Rep U k (fun y => Q (Projective.square U (y,x))) := by
    induction u with
    | zero => exact ⟨Rep.zero _ _,Rep.zero _ _⟩
    | const => exact ⟨Rep.const _ _,Rep.const _ _⟩
    | add _ _ a b => exact ⟨a.1.add b.1,a.2.add b.2⟩
    | step i _ a =>
      refine ⟨a.1.mul ((Rep.coord U i.2).scalar (U x i.1)),a.2.mul ?_⟩
      simpa only [Projective.square,tensor,mul_comm (U x i.2)] using
        (Rep.coord U i.1).scalar (U x i.2)
  exact t _ (slices a p.1).1 (fun y hy => t _ (slices a y).2
    (fun x hx => z _ (Finset.mem_product.mpr ⟨hx,hy⟩)) p.1) p.2

variable {G : Type} [AddCommGroup G] {A : G → I → K}

theorem Law.sum_bound (a : Law A) (u : X → G)
    (sur : Function.Surjective (fun p : X × X => u p.1 + u p.2))
    (h : Capacity (fun x => A (u x)) (2*d) n) : Capacity A d (n*n) := by
  apply Capacity.of_surj _ sur
  exact h.square.of_maps (a.plus (X := X × X) (fun p => u p.1) (fun p => u p.2))

theorem Capacity.tensor (h : Capacity U ((1+e)*d) n) (a : Maps U V e) :
    Capacity (Projective.tensor U V) d n := h.of_maps ((Maps.same U).both a)

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Law.sum_bound
