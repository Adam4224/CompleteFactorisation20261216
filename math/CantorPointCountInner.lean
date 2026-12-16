module

public import CantorPointCountMarks

@[expose] public section

/-! Astra 6.2. The extension points over a base abscissa
contribute two ordinates at each nonbranch abscissa. -/
noncomputable section
namespace CantorPointCountInner
open Polynomial CantorPointCountBase CantorPointCountField
open CantorPointCountExtension CantorPointCountMarks
open scoped Polynomial Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem lift_two_ne_zero (two : (2:Base p) ≠ 0) : (2:Ext p) ≠ 0 := by
  intro e
  have h : lift p (2 : Base p) = lift p 0 := by
    simpa only [map_ofNat, map_zero] using e
  exact two (lift_injective (p := p) h)

theorem square_fibre (two : (2:Base p) ≠ 0) (a : Base p) :
    Nat.card {y : Ext p // y^2 = lift p a} + (if a=0 then 1 else 0) = 2 := by
  by_cases az : a=0
  · subst a
    have c : Nat.card {y : Ext p // y^2 = lift p 0} = 1 := by
      have onlyZero (y : Ext p) : y^2 = lift p 0 ↔ y = 0 ∨ y = 0 := by
        simp
      rw [card_two_values (0:Ext p) 0 _ onlyZero,if_pos rfl]
    rw [c]
    simp
  · obtain ⟨r,hr⟩ := lift_has_square_root a
    have rn : r ≠ 0 := by
      intro rz
      apply az
      apply lift_injective
      simpa [rz,eq_comm] using hr
    have diff : r ≠ -r := by
      intro same
      have e : 2*r = 0 := by linear_combination same
      exact (mul_ne_zero (lift_two_ne_zero two) rn) e
    have solutions (y : Ext p) : y^2 = lift p a ↔ y = r ∨ y = -r := by
      rw [← hr]
      constructor
      · intro e
        have h : (y-r)*(y+r)=0 := by linear_combination e
        exact (mul_eq_zero.mp h).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
      · rintro (rfl | rfl) <;> simp
    rw [card_two_values r (-r) _ solutions,if_neg diff,if_neg az]

abbrev InnerPoint (f : (Base p)[X]) := {z : ExtPoint f // IsBase z.1.1}

abbrev Above (f : (Base p)[X]) (r : Base p) := {y : Ext p // y^2 = lift p (f.eval r)}

def innerPointEquiv (f : (Base p)[X]) : (Σ r : Base p,Above f r) ≃ InnerPoint f :=
  Equiv.ofBijective (fun z =>
    ⟨⟨(lift p z.1,z.2.1),by rw [eval_lift]; exact z.2.2⟩,⟨z.1,rfl⟩⟩) (by
    constructor
    · rintro ⟨r,y⟩ ⟨s,z⟩ eq
      have rs : lift p r = lift p s := congrArg (fun a : InnerPoint f => a.1.1.1) eq
      have e := lift_injective rs
      subst s
      have yz : y.1 = z.1 := congrArg (fun a : InnerPoint f => a.1.1.2) eq
      have ez := Subtype.ext yz
      cases ez
      rfl
    · rintro ⟨⟨⟨x,y⟩,point⟩,⟨r,eq⟩⟩
      have hy : y^2 = lift p (f.eval r) := by
        rw [←eval_lift,eq]
        exact point
      exact ⟨⟨r,⟨y,hy⟩⟩,Subtype.ext (Subtype.ext (Prod.ext eq rfl))⟩)

def branchEquiv (f : (Base p)[X]) : {r : Base p // f.eval r=0} ≃ BranchPoint f :=
  Equiv.ofBijective (fun r => ⟨⟨(r.1,0),by simp [r.2]⟩,rfl⟩) (by
    constructor
    · intro a b e
      exact Subtype.ext (congrArg (fun z : BranchPoint f => z.1.1.1) e)
    · rintro ⟨⟨⟨r,y⟩,hy⟩,ey⟩
      change y=0 at ey
      subst y
      have zr : f.eval r = 0 := by simpa [eq_comm] using hy
      exact ⟨⟨r,zr⟩,rfl⟩)

theorem inner_point_card (f : (Base p)[X]) (two : (2:Base p) ≠ 0) :
    Nat.card (InnerPoint f) + Nat.card (BranchPoint f) = 2*p := by
  letI (r : Base p) : Fintype (Above f r) := Fintype.ofFinite _
  rw [←Nat.card_congr (innerPointEquiv f),←Nat.card_congr (branchEquiv f)]
  conv_lhs =>
    lhs
    rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp_rw [←Nat.card_eq_fintype_card (α := Above f _)]
  rw [←indicator_sum (fun r : Base p => f.eval r = 0),←Finset.sum_add_distrib]
  calc
    _ = ∑ _r : Base p,2 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : f.eval r=0
      · rw [if_pos h]
        simpa only [if_pos h] using square_fibre two (f.eval r)
      · rw [if_neg h]
        simpa only [if_neg h] using square_fibre two (f.eval r)
    _ = _ := by simp [ZMod.card,mul_comm]

theorem ext_point_partition (f : (Base p)[X]) :
    Nat.card (ExtPoint f) = Nat.card (InnerPoint f) + Nat.card (OuterPoint f) := by
  rw [←Nat.card_congr (Equiv.sumCompl (fun z : ExtPoint f => IsBase z.1.1)),Nat.card_sum]


end CantorPointCountInner
