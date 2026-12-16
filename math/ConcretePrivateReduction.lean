module

public import KalaiCompositeRow
public import Batteries.Tactic.OpenPrivate
public import Mathlib.Data.List.Basic
import all KalaiCompositeHalving

@[expose] public section

/-! Astra 6.2. A table of actual integer norms suffices for the early
divisor exit. Changing a reduction witness only changes a global sign. -/
namespace ConcretePrivateReduction
open KalaiCompositeHalving KalaiCompositeRow RamifiedTranslation
open scoped BigOperators
open Finset
set_option maxHeartbeats 2400000

def firstGcd (N : ℕ) : List ℕ→Option {d : ℕ // proper N d}
  | []=>none
  | a::xs=>
    let g:=a.gcd N
    if h : 1<g ∧ g<N then some ⟨g,h.1,h.2,Nat.gcd_dvd_right a N⟩ else firstGcd N xs

theorem firstGcd_iff (N : ℕ) (xs : List ℕ) :
    (firstGcd N xs).isSome ↔ ∃a∈xs,proper N (a.gcd N) := by
  induction xs with
  | nil => simp [firstGcd]
  | cons a xs ih =>
    by_cases yes : 1<a.gcd N ∧ a.gcd N<N
    · constructor
      · intro _
        exact ⟨a,List.mem_cons_self,yes.1,yes.2,Nat.gcd_dvd_right _ _⟩
      · intro _
        simp [firstGcd,yes]
    · rw [firstGcd,dif_neg yes,ih]
      constructor
      · rintro ⟨b,mem,h⟩
        exact ⟨b,List.mem_cons_of_mem a mem,h⟩
      · rintro ⟨b,mem,h⟩
        rcases List.mem_cons.mp mem with eq|tail
        · exact False.elim (yes (eq ▸ ⟨h.1,h.2.1⟩))
        · exact ⟨b,tail,h⟩

private theorem unit_loses {N : ℕ} [NeZero N] {x y : ZMod N} (unit : IsUnit (y-x)) :
    ¬separates x y := by
  have h : IsUnit (((y-x).val:ℕ):ZMod N):=by simpa using unit
  have cop:= (ZMod.isUnit_iff_coprime (y-x).val N).mp h
  intro sep
  exact (Nat.lt_irrefl 1) (cop.gcd_eq_one ▸ sep.1)

theorem separates_iff_mixed {N : ℕ} [NeZero N] {x y : ZMod N} (two : IsUnit (2:ZMod N))
    (unit : IsUnit x) (sq : y^2=x^2) : separates x y ↔ ¬sameSign y x := by
  refine ⟨?_,fun ns=>by by_contra lost;exact ns (loss_global_sign sq lost)⟩
  intro sep h
  rcases h with h|h
  · rw [h] at sep
    have g := sep.2.1
    simp at g
  · apply unit_loses _ sep
    rw [h,show -x-x = -((2:ZMod N)*x) by ring]
    exact (two.mul unit).neg

open private RowReduction.same sign_left_mul sign_prod from KalaiCompositeHalving
open KalaiCompositeHalving (prodRoot)

theorem value_independent {u v : ℕ} [Fact (2<u)] [Fact (2<v)]
    {ι ν : Type} [Fintype ν] {I : NormRep u v} {J : ι→NormRep u v}
    (source : ν ↪ ι) (early : RawFibre I J →Prop)
    (a b : ∀t,¬early t → ∀i,RowReduction I (J (source i)) (t (source i)).val)
    (t : RawFibre I J) :
    sameSign (compareValue source early a t) (compareValue source early b t) := by
  classical
  by_cases e : ¬early t
  · simp only [compareValue,dif_pos e,prodRoot]
    apply sign_left_mul
    apply sign_prod
    intro i _
    exact RowReduction.same (by
      have h : (4:ℤ)<(u:ℤ)*(v:ℤ) := by exact_mod_cast KalaiCompositeRow.large (u:=u) (v:=v)
      nlinarith only [h]) (b t e i) (a t e i) rfl
  · simp [compareValue,e,sameSign]
end ConcretePrivateReduction
set_option linter.hashCommand false in
#print axioms ConcretePrivateReduction.firstGcd_iff
set_option linter.hashCommand false in
#print axioms ConcretePrivateReduction.separates_iff_mixed
set_option linter.hashCommand false in
#print axioms ConcretePrivateReduction.value_independent
