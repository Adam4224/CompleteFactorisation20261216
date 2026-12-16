module

public import BitGenusCMCurveMeet

@[expose] public section

/-! An intersection of a theta hyperplane with a translate is closed under taking algebraic hulls. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]


namespace HomRing
variable {W : G → I → K} {D : Model W} {S : Set D.Carrier}

theorem hull_shift (r : D.Regular) (z : D.Carrier) {x} (hx : x ∈ hull D S) :
    x+z ∈ hull D ((fun y => y+z) '' S) := by
  intro d F h v
  obtain ⟨j,a,_,e⟩ := D.sum_vec x z
  let A := fun X => D.col j X (D.vec z)
  have u := h.comp (P := A) (fun i => r.column (A := id) (B := fun _ => D.vec z)
    (fun k => Form.coord k) (fun _ => Form.const _) i j)
  rw [e,h.scale]
  refine mul_eq_zero_of_right _ (hx u ?_)
  intro y hy
  obtain ⟨b,p⟩ := D.col_vec y z j
  change F (D.col j (D.vec y) (D.vec z)) = 0
  rw [p,h.scale,v _ ⟨y,hy,rfl⟩,mul_zero]

theorem meets_slice [IsAlgClosed K] (r : D.Regular) (fin : FiniteCoords W)
    {F H} (p : Form 1 F) (z : D.Carrier)
    (inf : {y | F (D.vec y) = 0 ∧ F (D.vec (y+z)) = 0}.Infinite)
    {t : G} (u : Form 1 H) (eq : ∀ x, H (W x)^2 = F (W (x+t)) * F (W (x-t))) :
    ∃ y, (F (D.vec y) = 0 ∧ F (D.vec (y+z)) = 0) ∧
      (F (D.vec (y+D.param t)) = 0 ∨ F (D.vec (y-D.param t)) = 0) := by
  obtain ⟨y,hy,v⟩ := meet_hyper fin inf u
  have h := Model.pair_vanish r p u eq y v
  rw [map_neg,← sub_eq_add_neg] at h
  refine ⟨y,⟨hy p (fun _ m => m.1),hull_shift r z hy p ?_⟩,h⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hx.2
end HomRing
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.meets_slice
