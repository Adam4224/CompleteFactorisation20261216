module

public import BitGenusCMIntersectionDescent
public import BitGenusTheta

@[expose] public section

/-! A difference cover with a two-point bound and the forced half-periods gives the full theta incidence law. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]


open BitGenusTheta
variable (S : Set G)

def DoubleBound := ∀ t : G, t ≠ 0 → ∀ x : Fin 3 → G, Function.Injective x →
  (∀ i, x i ∈ S ∧ x i+t ∈ S) → False

theorem exhaust_pair (h : DoubleBound S) {t x y z : G} (ht : t ≠ 0)
    (hx : x ∈ S ∧ x+t ∈ S) (hy : y ∈ S ∧ y+t ∈ S) (hz : z ∈ S ∧ z+t ∈ S)
    (ne : x ≠ y) : z = x ∨ z = y := by
  by_contra! e
  apply h t ht ![x,y,z]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [ne,e.1,e.2,Ne.symm ne,Ne.symm e.1,Ne.symm e.2]
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz

def Halves := ∀ t : G, t ≠ 0 → t+t = 0 → ∃ u, u+u = 0 ∧ u ∈ S ∧ u+t ∈ S

theorem unique_double (h : DoubleBound S) (k : Halves S) {a x y : G} (ha : a ≠ 0)
    (hx : x ∈ S) (hy : y ∈ S) (ex : x+x = a) (ey : y+y = a) : x = y := by
  by_contra ne
  let t := y-x
  have ht : t ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  have tt : t+t = 0 := by unfold t; rw [sub_add_sub_comm,ex,ey,sub_self]
  obtain ⟨u,uu,p,q⟩ := k t ht tt
  have r : u+t+t ∈ S := by rwa [add_assoc,tt,add_zero]
  have s : x+t ∈ S := by simpa [t] using hy
  have d := exhaust_pair S h ht ⟨p,q⟩ ⟨q,r⟩ ⟨hx,s⟩ (by simp [ht])
  apply ha
  rw [← ex]
  rcases d with e|e
  · rwa [e]
  · rw [e,add_add_add_comm,tt,uu,add_zero]

def makeTheta [Infinite G] (sym : ∀ x, -x ∈ S ↔ x ∈ S)
    (cov : ∀ t : G, t ≠ 0 → ∃ x, x ∈ S ∧ x+t ∈ S)
    (h : DoubleBound S) (k : Halves S) : Theta G where
  S := S
  infinite := by
    intro fin
    apply Set.infinite_univ (α := G)
    apply ((fin.prod fin).image (fun z => z.2-z.1) |>.insert (0:G)).subset
    intro t _
    by_cases ht : t = 0
    · exact .inl ht
    obtain ⟨x,hx,hy⟩ := cov t ht
    exact .inr ⟨(x,x+t),⟨hx,hy⟩,by simp⟩
  c := 0
  symmetry x := by rw [zero_sub,sym]
  intersection a ha := by
    have n := neg_ne_zero.mpr ha
    have flip (x : G) (hx : x ∈ S ∧ x + -a ∈ S) : a-x ∈ S ∧ (a-x)+ -a ∈ S := by
      rw [show a-x = -(x + -a) by abel,show -(x + -a) + -a = -x by abel,sym,sym]
      exact hx.symm
    obtain ⟨u,hu⟩ := cov _ n
    have e (x : G) (hx : x ∈ S ∧ x + -a ∈ S) (ne : x ≠ a-x) :
        ∀ z, z ∈ S ∧ z + -a ∈ S → z = x ∨ z = a-x :=
      fun _ hz => exhaust_pair S h n hx (flip _ hx) hz ne
    have g (x : G) (hx : x ∈ S ∧ x + -a ∈ S) : x = u ∨ x = a-u := by
      by_cases r : u = a-u
      · by_cases l : x = a-x
        · exact .inl (unique_double S h k ha hx.1 hu.1 (eq_sub_iff_add_eq.mp l) (eq_sub_iff_add_eq.mp r))
        rcases e x hx l u hu with w|w
        · exact .inl w.symm
        · exact .inr (by rw [w,sub_sub_cancel])
      exact e u hu r x hx
    refine ⟨u,a-u,fun x => ?_,fun x hx eq => ?_⟩
    · rw [sub_eq_add_neg]
      exact ⟨g x,by rintro (rfl|rfl); exact hu; exact flip _ hu⟩
    · rw [zero_add] at eq
      have t : x + -a ∈ S := by rw [← eq,show x + -(x+x) = -x by abel,sym]; exact hx
      rcases g x ⟨hx,t⟩ with w|w
      · exact eq_sub_iff_add_eq.mpr (by rwa [← w])
      · have xu : x = u := sub_right_inj.mp ((eq_sub_iff_add_eq.mpr eq).symm.trans w)
        exact xu.symm.trans w
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.makeTheta
