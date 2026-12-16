module

public import BitGenusThetaPoleNorm

@[expose] public section

/-! Count zeros with the multiplicity supplied by the norm. -/
noncomputable section
namespace BitGenusThetaSections
open BitGenusGeometricMark Polynomial Module
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500
variable {U K : Type} [Field K]
namespace Quintic
variable {x y : U → K} {i : U → U} (Q : Quintic x y i)

theorem fibre_bound {a b : K[X]} (ne : Q.norm a b ≠ 0) (s : Finset U)
    (h : ∀ u ∈ s, a.eval (x u) + b.eval (x u) * y u = 0) (t : K) :
    (s.filter (fun u => t = x u)).card ≤ (Q.norm a b).rootMultiplicity t := by
  let A := s.filter (fun u => t = x u)
  change A.card ≤ _
  by_cases big : 1 < A.card
  · obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp big
    obtain ⟨su,tu⟩ := Finset.mem_filter.mp hu
    obtain ⟨sv,tv⟩ := Finset.mem_filter.mp hv
    have sub : A ⊆ {u,i u} := by
      intro w hw
      have tw := (Finset.mem_filter.mp hw).2
      simpa only [Finset.mem_insert,Finset.mem_singleton] using
        (Q.cover.fibers u w).mp (tw.symm.trans tu)
    apply ((Finset.card_le_card sub).trans Finset.card_le_two).trans
    rw [tu,le_rootMultiplicity_iff ne]
    exact Q.double_root (tv.symm.trans tu) uv (h _ su) (h _ sv)
  by_cases pos : A.card = 0
  · rw [pos];exact Nat.zero_le _
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero pos)
  obtain ⟨su,tu⟩ := Finset.mem_filter.mp hu
  apply (not_lt.mp big).trans
  rw [tu,le_rootMultiplicity_iff ne,pow_one]
  exact Q.single_root (h _ su)

include Q in
theorem zero_bound (n : ℕ) : ZeroBound (pole x y n) n := by
  rintro g ⟨a,b,ha,hb,e⟩ α _ j inj big z
  by_cases eq : Q.norm a b = 0
  · obtain ⟨rfl,rfl⟩ := Q.norm_zero eq
    funext u
    simp [e]
  let : Fintype α := Fintype.ofFinite _
  let s := Finset.univ.image j
  have h (u) (hu : u ∈ s) : a.eval (x u) + b.eval (x u) * y u = 0 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hu
    rw [← e,z]
  have le : s.val.map x ≤ (Q.norm a b).roots := by
    apply Multiset.le_iff_count.mpr
    intro t
    rw [Multiset.count_map,← Finset.filter_val,Finset.card_val,count_roots]
    exact Q.fibre_bound eq s h t
  have d := (Multiset.card_le_card le).trans ((card_roots' _).trans (Q.norm_degree ha hb))
  rw [Multiset.card_map,Finset.card_val,Finset.card_image_of_injective _ inj,Finset.card_univ,
    ← Nat.card_eq_fintype_card] at d
  exact (big.not_ge d).elim

end Quintic
end BitGenusThetaSections
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.Quintic.zero_bound
