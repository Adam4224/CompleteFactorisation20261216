module

public import BitGenusCMTranslates

@[expose] public section

/-! Divisible parameter groups have no proper finite-index stabilizers. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

variable {J : Type} {U : G → J → K}
namespace ClosedSet
open MvPolynomial


theorem trivial_orbit {S : Set G} {C : Finset (Set G)} (h : ∀ z, tr S z ∈ C)
    (div : ∀ n : ℕ, 0 < n → ∀ x : G, ∃ y, n • y = x) (x : G) : tr S x = S := by
  obtain ⟨y,rfl⟩ := div _ (Nat.factorial_pos C.card) x
  obtain ⟨m,hm,n,hn,e,r⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (C.card+1)) (t := C) (f := fun n => tr S (n • y))
    (by simp) (fun i _ => h _)
  have a : ∃ d : ℕ, 0 < d ∧ d ≤ C.card ∧ tr S (d • y) = S := by
    have f (i j : ℕ) (q : i < j) (v : j ∈ Finset.range (C.card+1))
        (eq : tr S (i • y) = tr S (j • y)) :
        ∃ d : ℕ, 0 < d ∧ d ≤ C.card ∧ tr S (d • y) = S := by
      rw [Finset.mem_range] at v
      refine ⟨j-i,by omega,by omega,?_⟩
      have g := congrArg (fun A => tr A (-(i • y))) eq.symm
      have u : (j-i) • y + i • y = j • y := by rw [← add_smul,Nat.sub_add_cancel q.le]
      have t : tr S 0 = S := by simp [tr]
      rw [eq_sub_of_add_eq u,sub_eq_add_neg]; simpa [tr_add,t] using g
    rcases e.lt_or_gt with t|t
    · exact f m n t hn r
    · exact f n m t hm r.symm
  obtain ⟨d,hd,v,t⟩ := a
  obtain ⟨k,g⟩ := Nat.dvd_factorial hd v
  rw [g,Nat.mul_comm,mul_smul]
  clear g
  induction k with
  | zero => simp [tr]
  | succ k ih => rw [succ_nsmul,← tr_add,ih,t]

theorem irreducible [Finite J] (U : G → J → K)
    (div : ∀ n : ℕ, 0 < n → ∀ x : G, ∃ y, n • y = x) : Atom U Set.univ := by
  obtain ⟨C,h⟩ := decomposition (U := U) (S := Set.univ) (fun _ _ f => (f trivial).elim)
  obtain ⟨S,a,g⟩ := finite_translates h
  obtain ⟨s,hs⟩ := a.2.1
  have r : S = Set.univ := Set.eq_univ_of_forall fun x => by
    rw [← trivial_orbit g div (s-x)]
    simpa [tr] using hs
  rwa [← r]
end ClosedSet

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.ClosedSet.irreducible
