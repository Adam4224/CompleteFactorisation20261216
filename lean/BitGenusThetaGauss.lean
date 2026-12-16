module

public import BitGenusTheta

@[expose] public section

/-! A degree-two Gauss map on a smooth theta divisor. Its fibres are the
orbits of reflection. In particular two distinct fixed points cannot
share a tangent. This last assertion follows from intersection with a
two-torsion translate, without a ramification hypothesis. -/
noncomputable section
namespace BitGenusTheta
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {G L : Type} [AddCommGroup G]

structure Gauss (G : Type) [AddCommGroup G] (L : Type) where
  S : Set G
  infinite : S.Infinite
  c : G
  symmetry : ∀ x, c - x ∈ S ↔ x ∈ S
  tangent : G → L
  parallel : ∀ x ∈ S, tangent (c - x) = tangent x
  zeros : ∀ l, ∃ Z : Multiset G, Z.card = 2 ∧ ∀ x, x ∈ Z ↔ x ∈ S ∧ tangent x = l
  translates : ∀ a : G, a ≠ 0 → ∃ Z : Multiset G, Z.card = 2 ∧
    (∀ x, x ∈ Z ↔ x ∈ S ∧ x - a ∈ S) ∧
    ∀ x ∈ Z, tangent x = tangent (x - a) → ({x,x} : Multiset G) ≤ Z

namespace Gauss
variable (D : Gauss G L)

theorem tangent_unique (a : G) (ha : a ≠ 0) {x y : G}
    (hx : x ∈ D.S) (hxa : x - a ∈ D.S) (hy : y ∈ D.S) (hya : y - a ∈ D.S)
    (eq : D.tangent x = D.tangent (x-a)) : y = x := by
  obtain ⟨Z,size,support,localLength⟩ := D.translates a ha
  have dbl := localLength x ((support x).mpr ⟨hx,hxa⟩) eq
  have he : ({x,x} : Multiset G) = Z := Multiset.eq_of_le_of_card_le dbl (by simp [size])
  have mem := (support y).mpr ⟨hy,hya⟩
  simpa [← he] using mem

def divisor : Theta G where
  S := D.S
  infinite := D.infinite
  c := D.c
  symmetry := D.symmetry
  intersection a ha := by
    obtain ⟨Z,size,support,_⟩ := D.translates a ha
    obtain ⟨P,Q,rfl⟩ := Multiset.card_eq_two.mp size
    refine ⟨P,Q,fun x => by rw [← support]; simp,fun x hx e => ?_⟩
    have eq : x-a = D.c-x := by
      calc
        _ = x+x-a-x := by abel
        _ = _ := by rw [e]; abel
    have uniq (y : G) (hy : y ∈ ({P,Q} : Multiset G)) : y = x := by
      obtain ⟨m,n⟩ := (support y).mp hy
      exact D.tangent_unique a ha hx (eq.symm ▸ (D.symmetry x).mpr hx) m n
        (by rw [eq,D.parallel x hx])
    exact (uniq P (by simp)).trans (uniq Q (by simp)).symm

theorem distinct {x y : G} (hx : x ∈ D.S) (hy : y ∈ D.S)
    (fx : D.c-x = x) (fy : D.c-y = y) (h : D.tangent y = D.tangent x) : y = x := by
  by_contra ne
  have first : x - (x-y) = y := by abel
  have second : y - (x-y) = x := by
    have X := sub_eq_iff_eq_add.mp fx
    have Y := sub_eq_iff_eq_add.mp fy
    calc
      _ = y+y-x := by abel
      _ = _ := by rw [← Y,fx]
  exact ne (D.tangent_unique (x-y) (sub_ne_zero.mpr (Ne.symm ne)) hx (first.symm ▸ hy)
    hy (second.symm ▸ hx) (by rw [first,h]))

theorem onto (l : L) : ∃ x ∈ D.S, D.tangent x = l := by
  obtain ⟨Z,size,mem⟩ := D.zeros l
  obtain ⟨P,Q,rfl⟩ := Multiset.card_eq_two.mp size
  exact ⟨P,(mem P).mp (by simp)⟩

theorem fibers {x y : G} (hx : x ∈ D.S) (hy : y ∈ D.S) :
    D.tangent y = D.tangent x ↔ y = x ∨ y = D.c-x := by
  refine ⟨fun h => ?_,by rintro (rfl|rfl); exact rfl; exact D.parallel x hx⟩
  obtain ⟨Z,size,mem⟩ := D.zeros (D.tangent x)
  obtain ⟨P,Q,rfl⟩ := Multiset.card_eq_two.mp size
  have both (z : G) (hz : z ∈ D.S) (e : D.tangent z = D.tangent x) :
      z = P ∨ z = Q := by simpa using (mem z).mpr ⟨hz,e⟩
  have a := both x hx rfl
  have b := both y hy h
  have c := both (D.c - x) ((D.symmetry _).mpr hx) (D.parallel _ hx)
  have d := both (D.c - y) ((D.symmetry _).mpr hy) ((D.parallel _ hy).trans h)
  by_cases fx : D.c - x = x
  · by_cases same : y = x
    · exact .inl same
    have ne : D.c - y ≠ x := fun e => same (by rw [← sub_sub_cancel D.c y,e,fx])
    have fy : D.c - y = y := by grind
    exact .inl (D.distinct hx hy fx fy h)
  · grind

end Gauss
end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Gauss.divisor
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Gauss.fibers
