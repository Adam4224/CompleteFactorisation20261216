module

public import BitGenusThetaQuartetRank

@[expose] public section

/-! Balanced quartets distinguish either sheet of two disjoint fibres. -/
noncomputable section
namespace BitGenusTheta.Theta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {G K : Type} [AddCommGroup G] [Field K] (T : Theta G)

theorem outside_axes (a b : G) : ∃ z, z ∉ T.axis a ∧ z ∉ T.axis b := by
  obtain ⟨t,_,ht⟩ := T.infinite.exists_notMem_finite
    (show ({a,b} : Set G).Finite by simp)
  have u := T.axis_cross (a := t) (b := a) (fun e => ht (.inl e))
  have v := T.axis_cross (a := t) (b := b) (fun e => ht (.inr e))
  obtain ⟨x,hx,e⟩ := (T.axis_infinite t).exists_notMem_finite (u.union v)
  exact ⟨x,fun w => e (.inl ⟨hx,w⟩),fun w => e (.inr ⟨hx,w⟩)⟩

theorem pad_pair (x a b : G) :
    ∃ c d : G, a+b+c+d = 0 ∧ x ∉ T.axis c ∧ x ∉ T.axis d := by
  obtain ⟨c,u,v⟩ := T.outside_axes (x-T.c) (-(x+a+b))
  refine ⟨c,-(a+b+c),add_neg_cancel _,fun h => u ?_,fun h => v ?_⟩
  · change c-(x-T.c) ∈ T.S
    rw [show c-(x-T.c) = T.c - (x-c) by abel,T.symmetry]
    exact h
  · change c - -(x+a+b) ∈ T.S
    rw [show c - -(x+a+b) = x - -(a+b+c) by abel]
    exact h

theorem distinguish (W : Submodule K (G → K)) (H : T.Quartets W) (x y : T.S)
    (hx : x ≠ T.flip x) (hy : y ≠ T.flip y) (dis : ¬ T.orbit x y) :
    ∃ f ∈ W, f x.val ≠ 0 ∧ f (T.flip x).val = 0 ∧ f y.val = 0 ∧ f (T.flip y).val = 0 := by
  let a := T.sum (T.flip x,y)
  let b := T.sum (T.flip y,T.flip y)
  have A (z : T.S) : z.val ∈ T.axis a ↔ z = T.flip x ∨ z = y :=
    T.minus_secant _ _ z (by rw [T.flip_flip];exact fun h => dis (.inl h))
  have B (z : T.S) : z.val ∈ T.axis b ↔ z = T.flip y := by
    exact (T.minus_secant _ _ z (show T.flip y ≠ T.flip (T.flip y) by
      rw [T.flip_flip]; exact Ne.symm hy)).trans (by simp)
  obtain ⟨c,d,e,hc,hd⟩ := T.pad_pair x.val a b
  obtain ⟨f,hf,h⟩ := H a b c d e
  refine ⟨f,hf,?_,(h _).mpr (.inl ((A _).mpr (.inl rfl))),
    (h _).mpr (.inl ((A _).mpr (.inr rfl))),(h _).mpr (.inr (.inl ((B _).mpr rfl)))⟩
  rw [ne_eq,h,A,B]
  have d' : ¬T.orbit y x := fun e => dis (T.orbit_symm e)
  exact fun E => E.elim (fun g => g.elim hx (fun s => d' (.inl s)))
    (fun g => g.elim (fun s => d' (.inr s)) (fun m => m.elim hc hd))

end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.distinguish
