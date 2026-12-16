module

public import BitGenusThetaComplement
public import BitGenusThetaSecants

@[expose] public section

/-! Enumerate the five remaining branches at a mark. The corresponding
four translates cut the six branches and a prescribed ordinary fibre. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {G : Type} [AddCommGroup G] (T : Theta G)

structure BranchOrder (r : T.Branch) where
  a : Fin 5 → T.Branch
  inj : Function.Injective a
  away : ∀ i, r ≠ a i
  all : ∀ x : T.Branch, x = r ∨ ∃ i, x = a i

theorem order_exists (six : Nat.card T.Branch = 6) (r : T.Branch) :
    Nonempty (T.BranchOrder r) := by
  let : Finite T.Branch := (Nat.card_ne_zero.mp (by rw [six]; decide)).2
  let : Fintype T.Branch := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.optionSubtypeNe r),Nat.card_eq_fintype_card,Fintype.card_option] at six
  let e := (Fintype.equivFinOfCardEq (show Fintype.card {x // x ≠ r} = 5 by omega)).symm
  refine ⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h),
    fun i => (e i).property.symm,fun x => or_iff_not_imp_left.mpr ?_⟩
  intro ne
  obtain ⟨i,h⟩ := e.surjective ⟨x,ne⟩
  exact ⟨i,(congrArg Subtype.val h).symm⟩

namespace BranchOrder
variable {T} {r : T.Branch} (A : T.BranchOrder r)

def x (i : Fin 5) : T.S := (A.a i).val

theorem six (z : T.S) : T.flip z = z ↔ z = r.val ∨ z = A.x 0 ∨ z = A.x 1 ∨
    z = A.x 2 ∨ z = A.x 3 ∨ z = A.x 4 := by
  constructor
  · intro h
    rcases A.all ⟨z,h⟩ with e|⟨i,e⟩
    · exact .inl (congrArg Subtype.val e)
    have u : z = A.x i := congrArg Subtype.val e
    fin_cases i <;> simp_all
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact r.property
    all_goals exact (A.a _).property

theorem balance (u : T.S) :
    T.sum (r.val,A.x 0) + T.sum (A.x 1,A.x 2) + T.sum (A.x 3,u) +
      T.sum (A.x 4,T.flip u) = 0 := by
  have e := T.complementary_pair r (A.a 0) (A.a 1) (A.a 2) (A.a 3) (A.a 4)
    (A.away _) (A.away _) (A.away _) (A.inj.ne (by decide)) (A.inj.ne (by decide))
    (A.inj.ne (by decide)) (fun z => by
      rcases A.all z with h|⟨i,h⟩
      · exact .inl h
      fin_cases i <;> simp_all)
  let v := T.branchSum (A.a 3,A.a 4)
  have t : T.sum (A.x 3,u) + T.sum (A.x 4,T.flip u) = v.val := by
    change (A.x 3).val + u.val - T.c + ((A.x 4).val + (T.c - u.val) - T.c) =
      (A.x 3).val + (A.x 4).val - T.c
    abel
  rw [add_assoc _ (T.sum (A.x 3,u)),t]
  exact (congrArg (· + v.val) e).trans v.property

end BranchOrder
end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.BranchOrder.balance
