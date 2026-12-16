module

public import BitGenusCMLocalRoots

@[expose] public section

/-! A degree-four section cutting out three copies of a translate on a prescribed open set. -/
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


theorem cube (r : D.Regular) (t : G) (u : Form 1 F) (v : Form 1 H) :
    ∃ P, Form 4 P ∧ ∀ x, P (W x) = F (W (x+t))^3 * H (W (x-3 • t)) := by
  obtain ⟨P,h,e⟩ := r.balanced t 0 (t+t) u u u v
  refine ⟨_,h,fun x => ?_⟩
  rw [← e]
  simp only [add_zero,sub_zero,show x-t+(t+t)=x+t by abel,show x-t-(t+t)=x-3 • t by abel]
  ring

structure Triple (D : Model W) (F : (I → K) → K) (t : G) (x : Z → G) where
  A : (I → K) → I → K
  P : (I → K) → K
  Q : (I → K) → K
  J : (I → K) → K
  ha : ∀ i, Form 2 (fun X => A X i)
  hp : Form 4 P
  hq : Form 4 Q
  hj : Form 2 J
  eq : ∀ X, Cone W X → P X * Q X = F (A X)^3 * J X
  shift : ∀ y, ∃ c : K, A (D.vec y) = c • D.vec (y+D.param t)
  units : ∀ i, Q (W (x i)) ≠ 0 ∧ J (W (x i)) ≠ 0 ∧
    ∃ c : K, c ≠ 0 ∧ A (W (x i)) = c • W (x i+t)

theorem triple [Infinite K] (r : D.Regular) (h : Form 1 F) (t : G) (x : Z → G) :
    Nonempty (Triple D F t x) := by
  obtain ⟨H,v,u⟩ := D.avoid_many (fun i => x i-t)
  obtain ⟨M,m,j⟩ := D.avoid_many (fun i => x i-3 • t)
  obtain ⟨L,l,z⟩ := D.avoid_many (fun i => x i+3 • t)
  obtain ⟨A,a,b,s⟩ := column r t v
  obtain ⟨T,g,k,_⟩ := column r (-(3 • t)) l
  obtain ⟨P,p,w⟩ := cube r t h m
  obtain ⟨Q,q,f⟩ := cube r (-t) v l
  have f' (y) : Q (W y) = H (W (y-t))^3 * L (W (y+3 • t)) := by
    rw [f,smul_neg,sub_neg_eq_add,sub_eq_add_neg y t]
  have e (y) : M (T (W y)) = L (W (y+3 • t)) * M (W (y-3 • t)) := by
    rw [k,sub_neg_eq_add,m.scale,pow_one,sub_eq_add_neg]
  refine ⟨⟨A,P,Q,fun X => M (T X),a,p,q,m.comp g,?_,s,fun i => ?_⟩⟩
  · exact fun X hx => transfer (p.mul q) (((h.comp a).pow 3).mul (m.comp g)) (fun y => by
      simp only [w,f',b,h.scale,pow_one,e];ring) hx
  · rw [f',e,b]
    exact ⟨mul_ne_zero (pow_ne_zero _ (u i)) (z i),mul_ne_zero (z i) (j i),_,u i,rfl⟩
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.triple
