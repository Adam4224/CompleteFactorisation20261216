module

public import BitGenusCMAlgebraicClosure

@[expose] public section

/-! The affine cone algebra, graded by an indeterminate recording scalar dilation. -/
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


def Xc (W : G → I → K) (i : I) : G → K[X] := fun x => C (W x i) * X

def ring (W : G → I → K) := Algebra.adjoin K (Set.range (Xc W))

def variableAt (W : G → I → K) (i : I) : ring W :=
  ⟨Xc W i,Algebra.subset_adjoin ⟨i,rfl⟩⟩

def FiniteCoords (W : G → I → K) : Prop :=
  ∃ s : Finset I, ∀ i, ∃ j ∈ s, ∃ a : K, ∀ x, W x i = a * W x j

theorem finite (h : FiniteCoords W) : Algebra.FiniteType K (ring W) := by
  rw [← Subalgebra.fg_iff_finiteType]
  obtain ⟨s,u⟩ := h
  have e : ring W = Algebra.adjoin K ↑(s.image (Xc W)) := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      obtain ⟨j,hj,a,v⟩ := u i
      have l : Xc W i = algebraMap K (G → K[X]) a * Xc W j := by
        funext x
        change C (W x i) * X = C a * (C (W x j) * X)
        rw [v,map_mul,mul_assoc]
      rw [l]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Algebra.subset_adjoin (Finset.mem_image_of_mem _ hj))
    · apply Algebra.adjoin_mono
      intro x hx
      obtain ⟨i,_,e⟩ := Finset.mem_image.mp hx
      exact ⟨i,e⟩
  rw [e]
  exact Subalgebra.fg_adjoin_finset _

theorem lift_form {P : (I → K) → K} (W : G → I → K) (h : Form d P) :
    (fun x => C (P (W x)) * X^d) ∈ ring W := by
  induction h with
  | zero => simp; exact (ring W).zero_mem
  | const a =>
    simp only [pow_zero,mul_one]
    exact (ring W).algebraMap_mem a
  | add _ _ u v =>
    simp only [map_add,add_mul]
    exact (ring W).add_mem u v
  | step i _ u =>
    convert (ring W).mul_mem u (variableAt W i).property using 1
    funext x
    simp only [Pi.mul_apply,variableAt,Xc,map_mul,pow_succ]
    ring

def lift (W : G → I → K) {P : (I → K) → K} (h : Form d P) : ring W :=
  ⟨_,lift_form W h⟩
end HomRing

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.lift
