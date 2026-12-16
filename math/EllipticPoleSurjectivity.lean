module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-! Astra 6.2. A rational function with linear term X and genuine
separated finite poles hits every finite abscissa over an algebraically
closed field, at an input away from those poles. -/
noncomputable section
namespace EllipticPoleSurjectivity
open Polynomial Finset
open scoped BigOperators Polynomial
set_option maxHeartbeats 7500000

variable {K : Type*} [Field K] [DecidableEq K]

def poleFactor (orders : K→ℕ) (u : K) : K[X] := (X-C u)^(orders u)

def denominator (poles : Finset K) (orders : K→ℕ) : K[X] :=
  ∏ u ∈ poles,poleFactor orders u

def cleared (poles : Finset K) (orders : K→ℕ) (residue : K→K[X]) (want : K) : K[X] :=
  (X-C want)*denominator poles orders+
    ∑ u ∈ poles,residue u*denominator (poles.erase u) orders

theorem denominator_monic (poles : Finset K) (orders : K→ℕ) :
    (denominator poles orders).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun u _=>(monic_X_sub_C u).pow _)

theorem split_denominator (poles : Finset K) (orders : K→ℕ) {u : K} (hu : u∈poles) :
    denominator poles orders=poleFactor orders u*denominator (poles.erase u) orders :=
  (Finset.mul_prod_erase poles (poleFactor orders) hu).symm

theorem eval_pole_factor (orders : K→ℕ) (x u : K) :
    (poleFactor orders u).eval x=(x-u)^(orders u) := by simp [poleFactor]

theorem eval_denominator (poles : Finset K) (orders : K→ℕ) (x : K) :
    (denominator poles orders).eval x=∏ u ∈ poles,(x-u)^(orders u) := by
  simp only [denominator,eval_prod,eval_pole_factor]

theorem eval_denominator_ne (poles : Finset K) (orders : K→ℕ) {x : K} (hx : x∉poles) :
    (denominator poles orders).eval x≠0 := by
  rw [eval_denominator]
  refine Finset.prod_ne_zero_iff.mpr (fun u hu=>pow_ne_zero _ (sub_ne_zero.mpr ?_))
  intro e
  subst u
  exact hx hu

theorem eval_at_pole (poles : Finset K) (orders : K→ℕ) (pos : ∀ u∈poles,0<orders u)
    {u : K} (hu : u∈poles) : (denominator poles orders).eval u=0 := by
  rw [split_denominator poles orders hu,eval_mul,eval_pole_factor,sub_self,zero_pow (pos u hu).ne',zero_mul]

theorem cleared_at (poles : Finset K) (orders : K→ℕ) (residue : K→K[X])
    (pos : ∀ u∈poles,0<orders u) (want : K) {u : K} (hu : u∈poles) :
    (cleared poles orders residue want).eval u=
      (residue u).eval u*(denominator (poles.erase u) orders).eval u := by
  unfold cleared
  simp only [eval_add,eval_mul,eval_at_pole poles orders pos hu,mul_zero,zero_add,eval_finsetSum]
  apply Finset.sum_eq_single u
  · intro v _ different
    have away : u∈poles.erase v := Finset.mem_erase.mpr ⟨different.symm,hu⟩
    rw [eval_at_pole _ _ (fun w hw=>pos w (Finset.mem_of_mem_erase hw)) away,mul_zero]
  · exact fun absent=>False.elim (absent hu)

theorem cleared_degree (poles : Finset K) (orders : K→ℕ) (residue : K→K[X])
    (proper : ∀ u∈poles,(residue u).natDegree<orders u) (want : K) :
    (cleared poles orders residue want).natDegree=(denominator poles orders).natDegree+1 := by
  have main : ((X-C want)*denominator poles orders).natDegree=(denominator poles orders).natDegree+1 := by
    rw [natDegree_mul (monic_X_sub_C want).ne_zero (denominator_monic poles orders).ne_zero,
      natDegree_X_sub_C,Nat.add_comm]
  have rest : (∑ u∈poles,residue u*denominator (poles.erase u) orders).natDegree≤
      (denominator poles orders).natDegree := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro u hu
    have one : (poleFactor orders u).Monic := (monic_X_sub_C u).pow _
    have d : (denominator poles orders).natDegree=
        orders u+(denominator (poles.erase u) orders).natDegree := by
      rw [split_denominator poles orders hu,natDegree_mul one.ne_zero (denominator_monic _ _).ne_zero]
      simp [poleFactor,(monic_X_sub_C u).natDegree_pow,natDegree_X_sub_C]
    exact natDegree_mul_le.trans (by rw [d]; exact Nat.add_le_add_right (proper u hu).le _)
  unfold cleared
  exact (natDegree_add_eq_left_of_natDegree_lt (rest.trans_lt (by omega :
    (denominator poles orders).natDegree<((X-C want)*denominator poles orders).natDegree))).trans main

theorem cleared_eval (poles : Finset K) (orders : K→ℕ) (residue : K→K[X])
    (want : K) {x : K} (hx : x∉poles) :
    (cleared poles orders residue want).eval x =
      (denominator poles orders).eval x*
        (x-want+∑ u∈poles,(residue u).eval x/(x-u)^(orders u)) := by
  simp only [cleared,eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_finsetSum,mul_add,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro u hu
    rw [split_denominator poles orders hu,eval_mul,eval_pole_factor]
    have nz : (x-u)^(orders u)≠0 := by
      apply pow_ne_zero _
      apply sub_ne_zero.mpr
      intro e
      subst u
      exact hx hu
    field_simp [nz] <;> ring

theorem reaches [IsAlgClosed K] (poles : Finset K) (orders : K→ℕ) (residue : K→K[X])
    (pos : ∀ u∈poles,0<orders u) (proper : ∀ u∈poles,(residue u).natDegree<orders u)
    (top : ∀ u∈poles,(residue u).eval u≠0) (want : K) :
    ∃ x : K,x∉poles ∧ x+∑ u∈poles,(residue u).eval x/(x-u)^(orders u)=want := by
  let P := cleared poles orders residue want
  have pd : 0<P.natDegree := by
    rw [show P=cleared poles orders residue want from rfl,cleared_degree _ _ _ proper]
    exact Nat.succ_pos _
  have pn : P≠0 := by intro z; rw [z,natDegree_zero] at pd; omega
  have deg : P.degree≠0 := by
    rw [degree_eq_natDegree pn]
    exact ne_of_gt (WithBot.coe_lt_coe.mpr pd)
  obtain ⟨x,root⟩ := IsAlgClosed.exists_root P deg
  change P.eval x=0 at root
  have off : x∉poles := by
    intro member
    have erased : x∉poles.erase x := Finset.notMem_erase _ _
    have value := cleared_at poles orders residue pos want member
    have nz := mul_ne_zero (top x member) (eval_denominator_ne (poles.erase x) orders erased)
    change (cleared poles orders residue want).eval x=0 at root
    rw [value] at root
    exact nz root
  refine ⟨x,off,?_⟩
  change (cleared poles orders residue want).eval x=0 at root
  rw [cleared_eval _ _ _ _ off] at root
  have z := (mul_eq_zero.mp root).resolve_left (eval_denominator_ne poles orders off)
  linear_combination z

end EllipticPoleSurjectivity
set_option linter.hashCommand false in
#print axioms EllipticPoleSurjectivity.reaches
