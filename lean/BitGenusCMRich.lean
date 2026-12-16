module

public import BitGenusThetaSixRelations
public import BitGenusCMRestrictedPair

@[expose] public section

/-! All finite tests occur in some Frobenius-fixed sample. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPWeilBox BitGenusWittCM BitGenusPeriodic Periods
open Periods.Normalized BitGenusTheta BitGenusGeometricMark Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

namespace CM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b} [Fact p.Prime]
variable (D : Common R) (J : Pairs p a b)
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)

omit [Fact p.Prime] in
theorem simultaneous_period (s : Finset (A J)) :
    ∃ n : ℕ, 0 < n ∧ ∀ z ∈ s, (F J)^[n] z = z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨m,hm,h⟩ := ih
    obtain ⟨n,hn,e⟩ := x.property
    have f : (F J)^[n] x = x := Subtype.ext ((iterate_val J n x).trans e)
    refine ⟨m*n,Nat.mul_pos hm hn,fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl|v
    · rw [Nat.mul_comm,Function.iterate_mul,Function.iterate_fixed f]
    rw [Function.iterate_mul,Function.iterate_fixed (h z v)]

omit [Fact p.Prime] in
def actionPower (n : ℕ) : A J ≃+ A J where
  toFun := (F J)^[n]
  invFun := (F J).symm^[n]
  left_inv := (F J).left_inv.iterate n
  right_inv := (F J).right_inv.iterate n
  map_add' x y := by
    induction n with
    | zero => rfl
    | succ n h => simp only [Function.iterate_succ_apply',h,map_add]

theorem rich : (thetaSet D J ord reg).Rich := by
  let T := thetaSet D J ord reg
  let C := curve D J ord reg
  intro L n
  let : Infinite T.S := T.infinite.to_subtype
  let a : Fin (n+1) ↪ T.S := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  let B := Finset.univ.map a
  obtain ⟨m,hm,h⟩ := simultaneous_period J (L ∪ B.image Subtype.val)
  let f := actionPower J m
  have stable : T.Stable f := by
    intro z
    change (F J)^[m] z ∈ T.S ↔ z ∈ T.S
    have q : T.Stable (F J) := (rational D J ord reg).stable
    clear h hm f
    induction m with
    | zero => exact Iff.rfl
    | succ m ih => rw [Function.iterate_succ_apply'];exact (q _).trans ih
  let S := {x : T.S | f x.val = x.val}
  have fin : S.Finite := by
    have small : {x | C.F^[m] x = x}.Finite := C.finite _ hm
    apply small.subset
    intro z hz
    exact Subtype.ext ((T.perm_iterate (rational D J ord reg).stable m z).trans hz)
  refine ⟨⟨f,stable,fin.toFinset,fun z => fin.mem_toFinset⟩,fun x hx =>
    h x (Finset.mem_union_left _ hx),?_⟩
  have incl : B ⊆ fin.toFinset := fun x hx => fin.mem_toFinset.mpr
    (h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  exact lt_of_lt_of_le (by simp [B]) (Finset.card_le_card incl)

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.rich
