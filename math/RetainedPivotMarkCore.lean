module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Astra 6.2. Infeasible marks among private rows are independent
after eliminating the high rational columns by their verified pivots.
The actual solve continues to use the original sparse rows. -/
noncomputable section
namespace RetainedPivotMarkCore
open Finset
open scoped Classical BigOperators

abbrev B := ZMod 2

variable {R C : Type*} [Fintype R] [Fintype C]

def Feasible (A : Matrix R C B) (r : R) : Prop :=
  ∃ x : R → B, x r=1 ∧ A.transpose.mulVecLin x=0

def bad (A : Matrix R C B) (privateIDs : Finset R) : Finset R :=
  privateIDs.filter (fun r => ¬Feasible A r)

def lift (A : Matrix R C B) (high : Finset C) (pivot : high → R) (row : R) : R → B :=
  Pi.single row 1 - ∑ p : high,A row p • Pi.single (pivot p) 1

theorem lift_mark (A : Matrix R C B) (high : Finset C) (pivot : high → R)
    (privateIDs : Finset R) («public» : ∀ p,pivot p ∉ privateIDs) (r m : R) (hm : m ∈ privateIDs) :
    lift A high pivot r m= if m=r then 1 else 0 := by
  classical
  have none (p : high) : m≠pivot p := fun e=>«public» p (e ▸ hm)
  simp [lift,Finset.sum_apply,Pi.single_apply,none]

private theorem image_single (A : Matrix R C B) (r : R) :
    A.transpose.mulVecLin (Pi.single r 1) = A r := by
  ext c
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_single]
  simp

private theorem image_high (A : Matrix R C B) (high : Finset C) (pivot : high → R)
    (identity : ∀ p q : high,A (pivot p) q = if p=q then 1 else 0)
    (r : R) (c : high) :
    (A.transpose.mulVecLin (lift A high pivot r)) c=0 := by
  classical
  simp only [lift,map_sub,map_sum,map_smul,image_single,Pi.sub_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,identity,mul_ite,mul_one,mul_zero]
  rw [sum_eq_single c]
  · simp
  · intro p _ hp
    exact if_neg hp
  · simp

def projected (A : Matrix R C B) (high : Finset C) (pivot : high → R) (r : R)
    (c : {c : C // c ∈ (univ : Finset C) \ high}) : B :=
  (A.transpose.mulVecLin (lift A high pivot r)) c

theorem independent_bad (A : Matrix R C B) (privateIDs : Finset R) (high : Finset C)
    (pivot : high → R)
    («public» : ∀ p,pivot p ∉ privateIDs)
    (identity : ∀ p q : high,A (pivot p) q=if p=q then 1 else 0) :
    LinearIndependent B (fun r : bad A privateIDs => projected A high pivot r) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g vanishes r
  let x : R → B := ∑ i : bad A privateIDs,(g i) • lift A high pivot i
  have allzero : A.transpose.mulVecLin x=0 := by
    ext c
    simp only [x,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    by_cases h : c∈high
    · exact sum_eq_zero (fun i _ => by rw [image_high A high pivot identity i ⟨c,h⟩,mul_zero])
    · have hlow : c ∈ (univ : Finset C) \ high := mem_sdiff.mpr ⟨mem_univ _,h⟩
      have st := congrFun vanishes ⟨c,hlow⟩
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,projected,Pi.zero_apply] using st
  have ri : r.val ∈ privateIDs := (mem_filter.mp r.property).1
  have coeff : x r=g r := by
    simp only [x,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,lift_mark A high pivot privateIDs «public» _ _ ri]
    rw [sum_eq_single r]
    · simp
    · intro i _ ir
      have neq : r.val ≠ i.val := fun eq=>ir (Subtype.ext eq.symm)
      simp [neq]
    · simp
  by_contra nz
  have small := ZMod.val_lt (g r)
  have not0 : (g r).val ≠ 0 := fun e=>nz (ZMod.val_injective 2 (by simpa using e))
  have is1 : (g r).val=1 := by omega
  have one : g r=1 := ZMod.val_injective 2 (is1.trans (show (1 : ZMod 2).val = 1 by decide).symm)
  exact (mem_filter.mp r.property).2 ⟨x,coeff.trans one,allzero⟩

/-- Exact count under a uniform mark on the realized private rows. -/
theorem bad_card (A : Matrix R C B) (privateIDs : Finset R) (high : Finset C)
    (pivot : high → R)
    («public» : ∀ p,pivot p ∉ privateIDs)
    (identity : ∀ p q : high,A (pivot p) q=if p=q then 1 else 0) :
    (bad A privateIDs).card ≤ ((univ : Finset C) \ high).card := by
  have h := (independent_bad A privateIDs high pivot «public» identity).fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,Fintype.card_coe] at h

theorem eighth (A : Matrix R C B) (privateIDs : Finset R) (high : Finset C)
    (pivot : high → R)
    («public» : ∀ p,pivot p ∉ privateIDs)
    (identity : ∀ p q : high,A (pivot p) q=if p=q then 1 else 0)
    (enough : 8*(Fintype.card C-high.card) ≤ privateIDs.card) :
    8*(bad A privateIDs).card ≤ privateIDs.card := by
  have cap := bad_card A privateIDs high pivot «public» identity
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at cap
  exact (Nat.mul_le_mul_left 8 cap).trans enough

end RetainedPivotMarkCore
#print axioms RetainedPivotMarkCore.eighth
