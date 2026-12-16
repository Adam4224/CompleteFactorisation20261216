module

public import BitGenusThetaAvoid

@[expose] public section

/-! Bound collisions between the two moving pairs in a relation of
length six. A nonfixed common summand forces the two sums to agree. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {G : Type} [AddCommGroup G] (T : Theta G)

theorem typical_ne [Finite (Two G)] (g : G) :
    T.Typical (fun z => z ≠ -(g+z)) := by
  let A := {z : G | z = -(g+z)}
  have fin : A.Finite := by
    by_cases h : A.Nonempty
    · obtain ⟨x,hx⟩ := h
      have e (a) (m : a ∈ A) : a+a = -g := by
        have eq : a = -(g+a) := m
        nth_rw 1 [eq]
        rw [neg_add]
        abel
      let j : A → Two G := fun t => ⟨t.val-x,by
        rw [sub_add_sub_comm,e _ t.property,e _ hx,sub_self]⟩
      have inj : Function.Injective j := fun _ _ he => Subtype.ext (sub_left_inj.mp
        (congrArg Subtype.val he))
      exact Set.finite_coe_iff.mp (Finite.of_injective j inj)
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact Set.finite_empty
  exact ⟨∅,fin.toFinset.card,fun U _ => ⟨fin.toFinset,
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _),fun z _ hz e => hz (fin.mem_toFinset.mpr e)⟩⟩

theorem moving_small {g : G} (ng : g ≠ 0) : T.Typical (fun z =>
    z ≠ -(g+z) → z ≠ 0 → -(g+z) ≠ 0 → T.Apart z (-(g+z))) := by
  let s (x : T.S) := -(g + T.sum (x,x))
  let pts (x : T.S) := (T.onto (s x)).choose
  let bad (x : T.S) : Finset G := {T.sum (x,(pts x).1), T.sum (x,(pts x).2)}
  have special : ∃ u : T.S, ∀ x, s x = 0 → x = u := by
    by_cases h : ∃ u, s u = 0
    · obtain ⟨u,hu⟩ := h
      refine ⟨u,fun x hx => ?_⟩
      have eq : T.sum (x,x) = T.sum (u,u) :=
        add_left_cancel (neg_injective (hx.trans hu.symm))
      by_cases n : T.sum (u,u) = 0
      · exact (ng (by simpa [s,n] using hu)).elim
      exact (T.unique _ _ n eq).elim (congrArg Prod.fst) (congrArg Prod.fst)
    obtain ⟨u,hu⟩ := T.infinite.nonempty
    exact ⟨⟨u,hu⟩,fun x hx => (h ⟨x,hx⟩).elim⟩
  obtain ⟨u,hu⟩ := special
  refine ⟨{g},3,fun U fix => ?_⟩
  let B := U.pts.biUnion bad
  have size : B.card ≤ U.pts.card * 2 := by
    apply Finset.card_biUnion_le_card_mul
    exact fun _ _ => Finset.card_le_two
  refine ⟨B ∪ U.pts.image (fun y => T.sum (u,y)),?_,?_⟩
  · apply (Finset.card_union_le ..).trans
    have v := Nat.add_le_add size (Finset.card_image_le (s := U.pts) (f := fun y => T.sum (u,y)))
    exact v.trans (by omega)
  rintro z fz nz diff n m x ⟨y,hy⟩ ⟨t,ht⟩
  have fw : U.σ (-(g+z)) = -(g+z) := by rw [map_neg,map_add,fix g (by simp),fz]
  have hx : x ∈ U.pts := by
    by_contra no
    have a := U.swap (x := x) (y := y) (by rw [hy];exact n) (by rw [hy,fz]) no
    have b := U.swap (x := x) (y := t) (by rw [ht];exact m) (by rw [ht,fw]) no
    exact diff (hy.symm.trans (by rw [← a,b,ht]))
  apply nz
  have q : T.sum (y,t) = s x := by
    have h : T.sum (x,y) + T.sum (x,t) = -g := by rw [hy,ht]; abel
    unfold s
    rw [neg_add,← h]
    simp only [sum]
    abel
  by_cases e : s x = 0
  · have a := hu x e
    subst x
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨y,U.summands (by rw [hy,fz]) hx,hy⟩)
  apply Finset.mem_union_left
  refine Finset.mem_biUnion.mpr ⟨x,hx,?_⟩
  have p : T.sum (pts x) = s x := (T.onto (s x)).choose_spec
  rcases T.unique _ _ (mt (fun h => p.symm.trans h) e) (q.trans p.symm) with eq|eq
  · have h : y = (pts x).1 := congrArg Prod.fst eq
    simp [bad,← hy,h]
  · have h : y = (pts x).2 := congrArg Prod.fst eq
    simp [bad,← hy,h]

end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.moving_small
