module

public import BitGenusCMProjectiveStability

@[expose] public section

/-! Finite intersections descend through a periodic two-torsion translation. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]


open Function
variable (f : G →+ G) (S : Set G)

theorem iter_add (n : ℕ) (x y : G) : f^[n] (x+y) = f^[n] x + f^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply',ih,map_add]

theorem repeat_set {b : G} (two : b+b = 0) (law : ∀ x, f x ∈ S ↔ x+b ∈ S)
    {m : ℕ} (ret : f^[m] b = b) (x : G) : f^[m+m] x ∈ S ↔ x ∈ S := by
  have z : f^[m] 0 = 0 := by
    simp
  have h (n : ℕ) : ∃ d, d+d = 0 ∧ f^[m] d = d ∧ ∀ u, f^[n] u + d ∈ S ↔ u ∈ S := by
    induction n with
    | zero => exact ⟨0,add_zero _,z,fun u => by simp⟩
    | succ n ih =>
      obtain ⟨d,dd,fd,g⟩ := ih
      refine ⟨f (d+b),?_,?_,fun u => ?_⟩
      · rw [← map_add,add_add_add_comm,dd,two,zero_add,map_zero]
      · rw [← iterate_succ_apply,iterate_succ_apply',iter_add,fd,ret]
      · rw [iterate_succ_apply',← map_add,law,add_assoc,add_assoc d b b,two,add_zero,g]
  obtain ⟨d,dd,fd,g⟩ := h m
  rw [iterate_add_apply,← g x,← g (f^[m] x + d),iter_add,fd,add_assoc,dd,add_zero]

theorem finite_return (inj : Injective f) {b t : G} (two : b+b = 0)
    (law : ∀ x, f x ∈ S ↔ x+b ∈ S)
    (hb : ∃ m : ℕ, 0 < m ∧ f^[m] b = b) (ht : ∃ n : ℕ, 0 < n ∧ f^[n] t = t)
    (fin : {y | y ∈ S ∧ y+t ∈ S}.Finite)
    {x : G} (hx : x ∈ S ∧ x+t ∈ S) : ∃ k : ℕ, 0 < k ∧ f^[k] x = x := by
  obtain ⟨m,hm,u⟩ := hb
  obtain ⟨n,hn,v⟩ := ht
  let r := m*n + m*n
  have hr : 0 < r := by unfold r; positivity
  have e : f^[r] t = t := by
    have h : f^[m*n] t = t := IsPeriodicPt.const_mul v m
    rw [show r = m*n+m*n from rfl,iterate_add_apply,h,h]
  have s := repeat_set f S two law (m := m*n) (IsPeriodicPt.mul_const u n)
  have mem (j : ℕ) : f^[r*j] x ∈ S ∧ f^[r*j] x + t ∈ S := by
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [Nat.mul_succ,add_comm,iterate_add_apply]
      exact ⟨(s _).mpr ih.1,by rw [← e,← iter_add]; exact (s _).mpr ih.2⟩
  let := fin.fintype
  obtain ⟨i,j,ne,h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun j : ℕ => (⟨f^[r*j] x,mem j⟩ : {y | y ∈ S ∧ y+t ∈ S}))
  have eq : f^[r*i] x = f^[r*j] x := congrArg Subtype.val h
  have aux (a c : ℕ) (lt : a < c) (p : f^[a] x = f^[c] x) :
      ∃ k : ℕ, 0 < k ∧ f^[k] x = x := by
    refine ⟨c-a,by omega,inj.iterate a ?_⟩
    rw [← iterate_add_apply,Nat.add_sub_of_le lt.le,p]
  rcases ne.lt_or_gt with l|l
  · exact aux _ _ (Nat.mul_lt_mul_of_pos_left l hr) eq
  · exact aux _ _ (Nat.mul_lt_mul_of_pos_left l hr) eq.symm
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.finite_return
