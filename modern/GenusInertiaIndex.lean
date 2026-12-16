module
public import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
public import Mathlib.RingTheory.RamificationInertia.Ramification
@[expose] public section
/-! Astra 6.2. A prime contracts without ramification to its inertia ring. -/
namespace GenusInertiaIndex
open Ideal
theorem under_eq_one {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra C B] [IsScalarTower A C B]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    (P : Ideal B) [P.IsMaximal] [P.IsInertiaRing G C]
    [IsDomain A] [IsDomain B] [IsDomain C] [Module.Finite A B]
    [Module.Flat A B] [Module.Flat C B] [Ring.HasFiniteQuotients A] [Ring.HasFiniteQuotients B]
    (hp : P.under A ≠ ⊥) : (P.under C).ramificationIdx A = 1 := by
  classical
  let p := P.under A
  let q := P.under C
  let H := P.inertia G
  letI : Module.Finite C B := Module.Finite.right A C B
  have hP : P ≠ ⊥ := by intro h; apply hp; simp [h]
  letI : NeZero p := ⟨hp⟩
  letI : p.IsMaximal := Ideal.IsMaximal.of_isMaximal_liesOver P p
  letI : q.IsMaximal := Ideal.IsMaximal.of_isMaximal_liesOver P q
  letI : P.LiesOver p := ⟨rfl⟩
  letI : P.LiesOver q := ⟨rfl⟩
  letI : q.LiesOver p := ⟨by simp [p,q,under_under]⟩
  letI : Algebra.HasSeparableResidueFieldsAt C B q :=
    Algebra.HasSeparableResidueFieldsAt.tower_top (A := A) p q
  have full : P.inertia H = ⊤ := by
    apply top_unique
    intro g _
    exact g.property
  have e : P.ramificationIdx A = P.ramificationIdx C := by
    rw [← ramificationIdxIn_eq_ramificationIdx p P G,
      ← ramificationIdxIn_eq_ramificationIdx q P H,
      ← card_inertia_eq_ramificationIdxIn (G:=G) p P,
      ← card_inertia_eq_ramificationIdxIn (G:=H) q P,full]
    exact (Nat.card_congr (Subgroup.topEquiv (G:=H)).toEquiv).symm
  have tower := ramificationIdx_tower (R:=A) q P
  rw [e] at tower
  exact (right_eq_mul₀ (P.ramificationIdx_pos C).ne').mp tower
end GenusInertiaIndex
#print axioms GenusInertiaIndex.under_eq_one
