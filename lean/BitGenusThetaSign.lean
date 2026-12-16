module

public import BitGenusThetaSixRelations

@[expose] public section

/-! An automorphism preserving every individual orbit on a symmetric
theta divisor fixes all its points or exchanges all its sheets. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {G : Type} [AddCommGroup G] (T : Theta G)

def based (r : T.Branch) (x : T.S) := x.val - r.val.val

theorem based_sum (r : T.Branch) (x y : T.S) :
    T.sum (x,y) = T.based r x + T.based r y := by
  rw [based,based,sub_add_sub_comm,T.diagonal_sum];rfl

theorem based_flip (r : T.Branch) (x : T.S) : T.based r (T.flip x) = -T.based r x := by
  have h := (T.canonical (x,T.flip x)).mpr rfl
  rw [T.based_sum r] at h
  exact eq_neg_of_add_eq_zero_right h

theorem based_inj (r : T.Branch) : Function.Injective (T.based r) :=
  fun _ _ h => Subtype.ext (sub_left_inj.mp h)

theorem shifted_finite {g : G} (n : g ≠ 0) :
    {x : T.S | x.val + g ∈ T.S}.Finite := by
  obtain ⟨a,b,h,_⟩ := T.intersection (-g) (neg_ne_zero.mpr n)
  have f : ({a,b} : Set G).Finite := by simp
  exact (f.preimage (Subtype.val_injective.injOn)).subset (by
    intro x hx
    exact (h _).mp ⟨x.property,by rw [sub_neg_eq_add];exact hx⟩)

variable [Finite (Two G)] (r : T.Branch)

theorem large_translate {X : Set T.S} (inf : X.Infinite) {g : G} (ng : g+g ≠ 0) :
    ∃ x ∈ X, let z := g + T.based r x
             z + z ≠ 0 ∧ ∀ y, T.based r y + T.based r y ≠ z + z := by
  let bad := fun t : Two G => {x : T.S | x.val + (g+t.val) ∈ T.S}
  have fin : (⋃ t, bad t).Finite := Set.finite_iUnion fun t => T.shifted_finite (by
    intro e
    exact ng (by rw [eq_neg_of_add_eq_zero_left e,← neg_add,t.property,neg_zero]))
  obtain ⟨x,hx,nx⟩ := inf.exists_notMem_finite fin
  let z := g+T.based r x
  have no (y : T.S) (h : T.based r y + T.based r y = z+z) : False := by
    let t : Two G := ⟨T.based r y-z,by rw [sub_add_sub_comm,h,sub_self]⟩
    have e : x.val + (g+t.val) = y.val := by
      change x.val + (g+(y.val-r.val.val-(g+(x.val-r.val.val)))) = _
      abel
    exact nx (Set.mem_iUnion.mpr ⟨t,show x.val + (g+t.val) ∈ T.S by rw [e];exact y.property⟩)
  exact ⟨x,hx,fun e => no r.val (by rw [based,sub_self,add_zero];exact e.symm),no⟩

theorem sign_large (f : G →+ G)
    (law : ∀ x, f (T.based r x) = T.based r x ∨ f (T.based r x) = -T.based r x)
    (inf : {x | f (T.based r x) = T.based r x}.Infinite) : ∀ z, f z = z := by
  have all (y) : f (T.based r y) = T.based r y := by
    by_contra ne
    have neg := (law y).resolve_left ne
    have non : T.based r y + T.based r y ≠ 0 := fun e => ne
      (neg.trans (eq_neg_iff_add_eq_zero.mpr e).symm)
    have small : {x : T.S | T.based r x + T.based r x = 0}.Finite := by
      let S := {x : T.S | T.based r x + T.based r x = 0}
      let j : S → Two G := fun x => ⟨T.based r x.val,x.property⟩
      exact Set.finite_coe_iff.mp (Finite.of_injective j (fun _ _ h =>
        Subtype.ext (T.based_inj r (congrArg Subtype.val h))))
    obtain ⟨a,ha,na⟩ := inf.exists_notMem_finite small
    obtain ⟨b,hb,nz,no⟩ := T.large_translate r inf (g := T.based r a) na
    let z := T.based r a + T.based r b
    have pos : f z = z := (map_add _ _ _).trans (congrArg₂ (· + ·) ha hb)
    obtain ⟨⟨s,t⟩,e⟩ := T.onto (z + T.based r y)
    rw [T.based_sum r] at e
    have w := congrArg f e
    rw [map_add,map_add,pos,neg] at w
    rcases law s with h|h <;> rcases law t with k|k <;> rw [h,k] at w
    · rw [e] at w
      exact non (eq_neg_iff_add_eq_zero.mp (add_left_cancel w))
    · apply no s
      calc
        _ = (T.based r s + T.based r t) + (T.based r s + -T.based r t) := by abel
        _ = _ := by rw [e,w];unfold z;abel
    · apply no t
      calc
        _ = (T.based r s + T.based r t) + (-T.based r s + T.based r t) := by abel
        _ = _ := by rw [e,w];unfold z;abel
    · rw [← neg_add,e,neg_add] at w
      exact nz (eq_neg_iff_add_eq_zero.mp (add_right_cancel w).symm)
  intro z
  obtain ⟨⟨s,t⟩,rfl⟩ := T.onto z
  rw [T.based_sum r,map_add,all,all]

theorem uniform_sign {H : Type} [AddCommGroup H] (f g : G ≃+ H)
    (law : ∀ x, f (T.based r x) = g (T.based r x) ∨ f (T.based r x) = -g (T.based r x)) :
    (∀ z, f z = g z) ∨ ∀ z, f z = -g z := by
  let h := (f.trans g.symm).toAddMonoidHom
  have e (x) : h (T.based r x) = T.based r x ∨ h (T.based r x) = -T.based r x := by
    change g.symm (f _) = _ ∨ g.symm (f _) = _
    rcases law x with a|a
    · exact .inl (by rw [a,g.symm_apply_apply])
    exact .inr (by rw [a,map_neg,g.symm_apply_apply])
  have k (z) : g (h z) = f z := g.apply_symm_apply _
  by_cases inf : {x | h (T.based r x) = T.based r x}.Infinite
  · left
    intro z
    exact (k z).symm.trans (congrArg g (T.sign_large r h e inf z))
  have neg (x) : (-h) (T.based r x) = T.based r x ∨ (-h) (T.based r x) = -T.based r x := by
    rw [AddMonoidHom.neg_apply]
    exact (e x).symm.imp neg_eq_iff_eq_neg.mpr (congrArg Neg.neg)
  let : Infinite T.S := T.infinite.to_subtype
  have many : {x | (-h) (T.based r x) = T.based r x}.Infinite := by
    apply (Set.not_infinite.mp inf).infinite_compl.mono
    intro x hx
    exact neg_eq_iff_eq_neg.mpr ((e x).resolve_left hx)
  right
  intro z
  have a := T.sign_large r (-h) neg many z
  rw [← k,neg_eq_iff_eq_neg.mp (show -(h z) = z from a),map_neg]

end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.uniform_sign
