module

public import BitGenusThetaDisplay

@[expose] public section

/-! The monic quintic depends on the five-element set alone. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
variable {X k K : Type} [Field k] [Field K]
open BitGenusThetaSections

open Polynomial
open scoped Polynomial

theorem root_product (a : Fin 5 → k) : branchPoly a = ∏ i, (Polynomial.X - C (a i)) := by
  simp [Fin.prod_univ_succ,branchPoly]
  ring

theorem root_order {a b : Fin 5 → k} (ha : Function.Injective a)
    (hb : Function.Injective b) (e : Set.range a = Set.range b) :
    branchPoly a = branchPoly b := by
  rw [root_product,root_product]
  let r : Set.range a ≃ Set.range b := {
    toFun x := ⟨x.val,e ▸ x.property⟩
    invFun y := ⟨y.val,e.symm ▸ y.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let i := (Equiv.ofInjective a ha).trans ((r).trans (Equiv.ofInjective b hb).symm)
  have h (j) : b (i j) = a j := congrArg Subtype.val ((Equiv.ofInjective b hb).apply_symm_apply
    (r (Equiv.ofInjective a ha j)))
  exact Fintype.prod_equiv i _ _ (fun j => by rw [h])

theorem root_iff (a : Fin 5 → k) (t : k) :
    (branchPoly a).eval t = 0 ↔ t ∈ Set.range a := by
  rw [root_product,eval_prod,Finset.prod_eq_zero_iff]
  simp only [eval_sub,eval_X,eval_C,Finset.mem_univ,true_and,sub_eq_zero,Set.mem_range,eq_comm]

end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.root_order
