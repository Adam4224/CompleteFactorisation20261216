module

public import BitGenusThetaCrossPad

@[expose] public section

/-! Simultaneous quartet evaluations for the same restricted section space. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {G : Type} [AddCommGroup G] (T : Theta G)
variable {H K : Type} [AddCommGroup H] [Field K] (q : H →+ G)
variable (W : Submodule K (T.S → K)) (f g : H → K)

def fourValue (f : H → K) (a b c d x : H) := f (x-a)*f (x-b)*f (x-c)*f (x-d)

structure Evaluation where
  wt : H → K
  nz : ∀ x, wt x ≠ 0
  zero : ∀ x, f x = 0 ↔ q x ∈ T.S
  eval : ∀ a b c d : H, a+b+c+d = 0 →
    ∃ F ∈ W, ∀ (x : H) (u : T.S), q x = u.val → fourValue f a b c d x = wt x * F u

variable {T q W f g} {a b c d x y : H} {z w : T.S}

namespace Evaluation
variable (E : T.Evaluation q W f)

include E

theorem axis (hx : q x = z.val) (a) : f (x-a) = 0 ↔ z.val ∈ T.axis (q a) := by
  rw [E.zero,map_sub,hx];rfl

theorem four_zero (hx : q x = z.val) :
    fourValue f a b c d x = 0 ↔ z.val ∈ T.axis (q a) ∨ z.val ∈ T.axis (q b) ∨
      z.val ∈ T.axis (q c) ∨ z.val ∈ T.axis (q d) := by
  simp only [fourValue,mul_eq_zero,E.axis hx,or_assoc]

theorem off (hx : q x = z.val) (hy : q y = w.val)
    (h : T.Anchor z w (q a) (q b) (q c) (q d)) :
    fourValue f a b c d x ≠ 0 ∧ fourValue f a b c d y ≠ 0 := by
  have u := h.clean.1.off
  have v := h.clean.2.1.off
  obtain ⟨r,s,t,l⟩ := h.clear
  simp only [ne_eq,E.four_zero hx,E.four_zero hy,not_or]
  exact ⟨⟨u.1,v.1,r,s⟩,u.2,v.2,t,l⟩

theorem vanishing (sur : Function.Surjective q) (h : T.Anchor z w (q a) (q b) (q c) (q d))
    (sum : a+b+c+d = 0) {t : T.S}
    (orb : ∀ u, T.orbit t u → u.val ∈ T.axis (q c) ∨ u.val ∈ T.axis (q d)) :
    ∃ F ∈ W, (∀ (x : H) (u : T.S), q x = u.val → fourValue f a b c d x = E.wt x * F u) ∧
      ∀ u, T.Base (q a) (q b) t u → F u = 0 := by
  obtain ⟨F,m,e⟩ := E.eval a b c d sum
  refine ⟨F,m,e,fun u p => ?_⟩
  obtain ⟨v,hv⟩ := sur u.val
  refine (mul_eq_zero.mp ((e v u hv).symm.trans ?_)).resolve_left (E.nz v)
  rw [E.four_zero hv,T.hit_axis h.clean.1.1.1,T.hit_axis h.clean.2.1.1.1]
  exact p.imp_right fun b => b.imp_right (orb u)

variable (E' : T.Evaluation q W g)

theorem proportional (sys : T.System W) (sur : Function.Surjective q)
    (hx : q x = z.val) (hy : q y = w.val)
    (h : T.Anchor z w (q a) (q b) (q c) (q d)) (sum : a+b+c+d = 0) :
    ∃ t : K, ∀ (v : H) (u : T.S), q v = u.val → fourValue f a b c d v ≠ 0 →
      fourValue (g/f) a b c d v = E'.wt v / E.wt v * t := by
  obtain ⟨r,ma,mb,ne,o⟩ := h.fiber
  obtain ⟨F,m,e,zf⟩ := E.vanishing sur h sum o
  obtain ⟨G,n,j,zg⟩ := E'.vanishing sur h sum o
  have l : F ≠ 0 := fun eq => (E.off hx hy h).1 (by rw [e x z hx,eq,Pi.zero_apply,mul_zero])
  obtain ⟨t,k⟩ := sys.unique h.clean.1.1 h.clean.2.1.1 h.clean.2.2.1 h.clean.2.2.2.1
    ma mb ne m l n zf zg
  refine ⟨t,fun v u hv nz => ?_⟩
  have law : fourValue (g/f) a b c d v = fourValue g a b c d v / fourValue f a b c d v := by
    simp only [fourValue,Pi.div_apply,div_mul_div_comm]
  rw [law,div_eq_iff nz,j _ _ hv,e _ _ hv,k]
  field_simp [E.nz v]

end Evaluation
end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.Evaluation.proportional
