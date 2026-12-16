module

public import BitGenusThetaBranch

@[expose] public section

/-! The sum of the six ramification points is three times the
symmetry centre. This balances four translates with one extra fibre. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {G : Type} [AddCommGroup G] (T : Theta G)

theorem diagonal_sum (a : T.Branch) : a.val.val + a.val.val = T.c :=
  sub_eq_zero.mp ((T.sum_zero a a).mpr rfl)

theorem disjoint_pair (a b c d : T.Branch) (cd : c ≠ d) (ac : a ≠ c) (ad : a ≠ d) :
    T.sum (a.val,b.val) ≠ T.sum (c.val,d.val) := by
  intro h
  have n : T.sum (c.val,d.val) ≠ 0 := mt (T.sum_zero c d).mp (Ne.symm cd)
  rcases T.unique _ _ n h with e|e
  · exact ac (Subtype.ext (congrArg Prod.fst e))
  · exact ad (Subtype.ext (congrArg Prod.fst e))

theorem outside_pair (a b c d y : T.Branch) (cd : c ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (e : T.sum (a.val,y.val) = T.sum (a.val,b.val) + T.sum (c.val,d.val)) : False := by
  apply T.disjoint_pair b y c d cd bc bd
  apply add_left_cancel (a := T.sum (a.val,b.val))
  rw [← e]
  simp only [sum]
  calc
    _ = a.val.val + y.val.val - T.c + (b.val.val + b.val.val - T.c) := by abel
    _ = _ := by rw [T.diagonal_sum,sub_self,add_zero]

theorem exchange (a b : T.Branch) :
    T.sum (a.val,b.val) = T.sum (b.val,a.val) := by simp only [sum,add_comm]

theorem complementary_pair (r a b c d e : T.Branch)
    (ra : r ≠ a) (rb : r ≠ b) (rc : r ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : ∀ x : T.Branch, x = r ∨ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) :
    T.sum (r.val,a.val) + T.sum (b.val,c.val) = T.sum (d.val,e.val) := by
  let u := T.branchSum (r,a)
  let v := T.branchSum (b,c)
  let t : Two G := ⟨u.val + v.val,by
    rw [add_add_add_comm,u.property,v.property,zero_add]⟩
  have n : t.val ≠ 0 := by
    intro h
    exact T.disjoint_pair r a b c bc rb rc
      ((eq_neg_of_add_eq_zero_left h).trans (eq_neg_iff_add_eq_zero.mpr v.property).symm)
  obtain ⟨x,y,ne,h⟩ := T.branch_pair t n
  have pair : T.sum (x.val,y.val) = T.sum (r.val,a.val) + T.sum (b.val,c.val) :=
    congrArg Subtype.val h
  have last (z w : T.Branch)
      (hz : T.sum (z.val,w.val) = T.sum (r.val,a.val) + T.sum (b.val,c.val)) : z = d ∨ z = e := by
    rcases all z with rfl|rfl|rfl|rfl|h
    · exact (T.outside_pair _ _ _ _ _ bc ab ac hz).elim
    · rw [T.exchange r z] at hz
      exact (T.outside_pair _ _ _ _ _ bc rb rc hz).elim
    · rw [add_comm] at hz
      exact (T.outside_pair _ _ _ _ _ ra rc.symm ac.symm hz).elim
    · rw [add_comm,T.exchange b z] at hz
      exact (T.outside_pair _ _ _ _ _ ra rb.symm ab.symm hz).elim
    · exact h
  have left := last x y pair
  have right := last y x ((T.exchange x y).symm.trans pair)
  rw [← pair]
  rcases left with rfl|rfl <;> rcases right with rfl|rfl <;>
    first | contradiction | rfl | exact T.exchange x y

end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.complementary_pair
