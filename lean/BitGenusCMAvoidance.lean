module

public import BitGenusCMProjectiveIntersection

@[expose] public section

/-! An infinite ground field allows a hyperplane avoiding any prescribed finite set of points. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

namespace Model
variable {W : G → I → K} {D : Model W} {q : ℕ} {s : G →+ G}


def Wide (D : Model W) :=
  ∀ {F H : (I → K) → K}, Form 1 F → Form 1 H →
    ∃ x : D.Carrier, F (D.vec x) = 0 ∧ H (D.vec x) = 0

theorem avoid [Infinite K] (s : Finset D.Carrier) :
    ∃ H, Form 1 H ∧ ∀ x ∈ s, H (D.vec x) ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.zero _,by simp⟩
  | @insert y s _ ih =>
    obtain ⟨H,h,v⟩ := ih
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (D.vne y)
    let b (x : D.Carrier) := -H (D.vec x) / D.vec x i
    obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset ((insert y s).image b)
    refine ⟨_,h.add ((Form.coord i).scalar a),fun x hx z => ?_⟩
    by_cases r : D.vec x i = 0
    · rcases Finset.mem_insert.mp hx with rfl|m
      · exact hi r
      · exact v x m (by simpa [r] using z)
    · apply ha
      refine Finset.mem_image.mpr ⟨x,hx,(div_eq_iff r).mpr ?_⟩
      exact (eq_neg_of_add_eq_zero_right z).symm

theorem Wide.infinite [Infinite K] (h : D.Wide) {F : (I → K) → K} (u : Form 1 F) :
    Set.Infinite {x | F (D.vec x) = 0} := by
  intro t
  obtain ⟨H,p,g⟩ := avoid t.toFinset
  obtain ⟨x,e,r⟩ := h u p
  exact g x (t.mem_toFinset.mpr e) r
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.Wide.infinite
