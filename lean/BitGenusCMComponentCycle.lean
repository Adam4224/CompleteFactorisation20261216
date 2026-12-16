module

public import BitGenusCMComponentPower

@[expose] public section

/-! Returning to a component produces an infinite stabilizer preserved by a positive Frobenius power. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

namespace HomRing
open Filtered
variable {W : G → I → K} {D : Model W} {S T : Set D.Carrier} {F H : (I → K) → K}
  {d e n m : ℕ} {Z : Type} [Fintype Z]

variable {A : Type} [AddCommGroup A] (j : A →+ D.Carrier)


open Function
theorem periodic_group {Z : Type} [Finite Z] (M : Z → AddSubgroup A)
    (f : A → A) (inj : Injective f)
    (push : ∀ z, ∃ w, ∀ a ∈ M z, f a ∈ M w)
    (z : Z) (h : Infinite (M z)) :
    ∃ w, Infinite (M w) ∧ ∃ n : ℕ, 0 < n ∧ ∀ a ∈ M w, f^[n] a ∈ M w := by
  choose g u using push
  have v (x : Z) (k : ℕ) (a) (ha : a ∈ M x) : f^[k] a ∈ M (g^[k] x) := by
    induction k with
    | zero => exact ha
    | succ k ih => rw [iterate_succ_apply',iterate_succ_apply'];exact u _ _ ih
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => g^[n] z)
  obtain ⟨a,b,l,r⟩ : ∃ a b, a < b ∧ g^[a] z = g^[b] z := by
    rcases ne.lt_or_gt with t|t
    · exact ⟨_,_,t,e⟩
    · exact ⟨_,_,t,e.symm⟩
  refine ⟨g^[a] z,?_,b-a,by omega,fun x hx => ?_⟩
  · exact Infinite.of_injective (fun y : M z => (⟨f^[a] y.val,v z a _ y.property⟩ : M (g^[a] z)))
      (fun _ _ eq => Subtype.ext (inj.iterate a (congrArg Subtype.val eq)))
  have t := v _ (b-a) x hx
  rwa [← iterate_add_apply,Nat.sub_add_cancel l.le,← r] at t

theorem obstruction (r : D.Regular) (fin : FiniteCoords W)
    (small : (components D S).Finite)
    (inf : {a | {x | x ∈ S ∧ x+j a ∈ S}.Infinite}.Infinite)
    {s : G →+ G} {q : ℕ} (P : D.Power s q)
    (hp : ∀ i, Form q (fun X => P.F X i)) (inj : Injective P.hom)
    (f : A →+ A) (i : Injective f) (e : ∀ a, P.hom (j a) = j (f a))
    (z : D.Carrier) (stable : ∀ x ∈ S, P.hom x + z ∈ S) :
    ∃ H : AddSubgroup A, Infinite H ∧ (∃ n : ℕ, 0 < n ∧ ∀ a ∈ H, f^[n] a ∈ H) ∧
      ∃ y, ∀ a ∈ H, y + j a ∈ hull D S := by
  let := small.fintype
  obtain ⟨T,t,h⟩ := stabilizer_infinite j r fin small inf
  obtain ⟨V,b,c⟩ := periodic_group (fun t : components D S => stabilizer j t.val) f i
    (next_component j P hp r inj f e z stable) ⟨T,t⟩ h
  obtain ⟨U,u,l,k⟩ := V.property
  obtain ⟨x,hx⟩ := l.1.nonempty
  refine ⟨_,b,c,x,fun a ha => hull_mono u ?_⟩
  rw [k,ha,← k]
  exact subset_hull D U hx
end HomRing
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.obstruction
