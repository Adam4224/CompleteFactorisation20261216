module

public import BitGenusCMOpenLoci

@[expose] public section

/-! Proper intersections with a translate have at most two parametrized points. -/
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

variable {F H L : (I → K) → K} {d : ℕ} {Z : Type} [Fintype Z]


open Filtered
theorem proper_intersection [IsAlgClosed K] (r : D.Regular) (fin : HomRing.FiniteCoords W)
    (wide : D.Wide) (limit : ∀ m, Rank W 1024 m → m ≤ 64^4)
    (h : Form 1 F) {z} (nz : F (W z) ≠ 0)
    {t : G} (small : {y | F (D.vec y) = 0 ∧ F (D.vec (y+D.param t)) = 0}.Finite)
    {x : Fin 3 → G} (inj : Function.Injective (D.param ∘ x))
    (inter : ∀ i, F (W (x i)) = 0 ∧ F (W (x i+t)) = 0)
    (a : FourthRoot W F x) (b : Twelfth D F t x) : False := by
  let V := fun X => a.A X * a.C X * (b.A X * b.C X * b.L X)
  have v : Form 43 V := (a.ha.mul a.hc).mul ((b.ha.mul b.hc).mul b.hl)
  have good (X) : V X ≠ 0 ↔ (a.A X ≠ 0 ∧ a.C X ≠ 0) ∧
      (b.A X ≠ 0 ∧ b.C X ≠ 0) ∧ b.L X ≠ 0 := by simp only [V,mul_ne_zero_iff]
  have atX (i) : V (W (x i)) ≠ 0 := by
    obtain ⟨g,u,w⟩ := b.units i
    exact (good _).mpr ⟨a.unit i,⟨g,u⟩,w⟩
  let U := {y | F (D.vec y) * V (D.vec y) ≠ 0}
  let S := {y | F (D.vec y) = 0 ∧ V (D.vec y) ≠ 0 ∧ b.P (D.vec y) ≠ 0}
  let T := {y | F (D.vec y) = 0 ∧ V (D.vec y) ≠ 0 ∧ b.P (D.vec y) = 0}
  have g (y) (hy : V (D.vec y) ≠ 0) :=
    b.shift y ((good _).mp hy).2.1.1 ((good _).mp hy).2.1.2
  have f : T.Finite := small.subset fun y u => ⟨u.1,(g y u.2.1).mp u.2.2⟩
  have j (i) : (D.param ∘ x) i ∈ T := by
    have u := (param_ne (D := D) v).mpr (atX i)
    have l (y) (e : F (W y) = 0) : F (D.vec (D.param y)) = 0 :=
      not_not.mp (mt (param_ne h).mp (not_not.mpr e))
    exact ⟨l _ (inter i).1,u,(g _ u).mpr (by rw [← map_add];exact l _ (inter i).2)⟩
  have l : Layer D S T 4 2 12 := by
    refine ⟨_,_,_,_,_,_,_,b.ha,b.hb,b.hc,b.hp,b.hl,rfl,fun y _ => b.eq y,
      deleted (U := S) (S := T) r fin wide h v f (fun _ i j k => ⟨i,j,k⟩) (fun _ w => ⟨w.1,w.2.1⟩),?_,?_⟩
    · intro y hy
      refine ⟨fun e => ?_,hy.2.2⟩
      apply mul_ne_zero ((good _).mp hy.2.1).2.1.1 hy.2.2
      rw [b.eq y,e,zero_pow (by decide : 12 ≠ 0),zero_mul]
    · intro y hy
      obtain ⟨⟨m,n⟩,w⟩ := ((good _).mp hy.2.1).2
      exact ⟨not_not.mp fun e => mul_ne_zero (pow_ne_zero 12 e) n
        (by rw [← b.eq y,hy.2.2,mul_zero]),m,w⟩
  obtain ⟨w,nw⟩ := Domain.inter r.dom h v nz (atX 0)
  refine obstruction limit l (U := U) ?_ inj j
  have eq (y) := transfer (a.ha.mul h) ((a.hb.pow 4).mul a.hc) a.eq (D.vcone y)
  refine ⟨_,_,_,_,_,_,_,a.ha,a.hb,a.hc,h,a.hc,rfl,fun y _ => eq y,
    ambient (U := U) (S := S) r (h.mul v) nw (fun _ u => u),?_,?_⟩
  · intro y hy
    obtain ⟨m,n⟩ := mul_ne_zero_iff.mp hy
    refine ⟨fun e => ?_,m⟩
    apply mul_ne_zero ((good _).mp n).1.1 m
    rw [eq y,e,zero_pow (by decide : 4 ≠ 0),zero_mul]
  · intro y hy
    obtain ⟨m,n⟩ := ((good _).mp hy.2.1).1
    exact ⟨not_not.mp fun e => mul_ne_zero (pow_ne_zero 4 e) n
      (by rw [← eq y,hy.1,mul_zero]),m,n⟩
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.proper_intersection
