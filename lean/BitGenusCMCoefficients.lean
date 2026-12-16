module

public import BitGenusCMCoordinateAlgebra

@[expose] public section

/-! The graded pieces consist precisely of the represented functions. The cone algebra has no zero divisors. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K]

variable {W : G → I → K} {d e : ℕ} {f g : G → K}

open Polynomial
namespace HomRing


theorem coeff_rep (r : ring W) (n : ℕ) : Rep W n (fun x => (r.val x).coeff n) := by
  obtain ⟨r,h⟩ := r
  change Rep W n (fun x => (r x).coeff n)
  induction h using Algebra.adjoin_induction generalizing n with
  | mem f g =>
    obtain ⟨i,rfl⟩ := g
    by_cases e : n = 1
    · subst n; simpa [Xc] using Rep.coord W i
    · simpa [Xc,coeff_C_mul,coeff_X,e,Ne.symm e] using Rep.zero W n
  | algebraMap a =>
    change Rep W n (fun _ => (C a).coeff n)
    by_cases e : n = 0
    · subst n; simpa using Rep.const W a
    · simpa [coeff_C,e] using Rep.zero W n
  | add a b _ _ u v =>
    simp only [Pi.add_apply,coeff_add]
    exact (u n).add (v n)
  | mul a b _ _ u v =>
    simp only [Pi.mul_apply,coeff_mul]
    let F := fun i : ℕ × ℕ => fun x => (a x).coeff i.1 * (b x).coeff i.2
    have f (s : Finset (ℕ × ℕ)) (hs : s ⊆ Finset.antidiagonal n) :
        Rep W n (fun x => ∑ i ∈ s, F i x) := by
      induction s using Finset.induction_on with
      | empty => simpa using Rep.zero W n
      | @insert i s hi ih =>
        have e := Finset.mem_antidiagonal.mp (hs (Finset.mem_insert_self _ _))
        have r : Rep W n (F i) := e ▸ (u i.1).mul (v i.2)
        simpa only [Finset.sum_insert hi] using r.add (ih (fun _ ht => hs (Finset.mem_insert_of_mem ht)))
    exact f _ le_rfl

theorem domain [AddCommGroup G] (r : Domain W) : IsDomain (ring W) := by
  have aux (a : ring W) (h : a ≠ 0) : ∃ i x, (a.val x).coeff i ≠ 0 := by
    by_contra! v
    apply h
    apply Subtype.ext
    funext x
    change a.val x = (0 : K[X])
    ext i
    rw [v,coeff_zero]
  suffices NoZeroDivisors (ring W) from NoZeroDivisors.to_isDomain _
  constructor
  intro a b h
  by_contra! v
  obtain ⟨i,x,hx⟩ := aux a v.1
  obtain ⟨j,y,hy⟩ := aux b v.2
  apply hy
  refine Rep.cancel r (coeff_rep a i) (coeff_rep b j) hx (fun z => ?_) y
  have e : a.val z * b.val z = 0 := congrFun (congrArg Subtype.val h) z
  rcases mul_eq_zero.mp e with u|u <;> simp [u]
end HomRing

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.domain
