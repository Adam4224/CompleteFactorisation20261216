module

public import LateAuxiliaryRowDebit
public import AuxiliaryRowRecurrence

@[expose] public section

/-! Astra 6.2. Recur over the exact generated auxiliary cap list on the
original field, counting carried labels once and charging newly active ones. -/
noncomputable section
namespace LateAuxiliaryFiniteRecurrence
open Filter Finset Real IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open LateAuxiliarySchedule LateAuxiliaryWindow
open LateAuxiliaryExecutedTree (Child children childData)
open LateAuxiliaryExecutedSchedule (ClosedLinks headCap capMatch rest links)
open LateAuxiliaryRecursiveSearch (status)
open LateAuxiliaryExecutionCounts (State)
open LateAuxiliaryRowDebit (debited seed factor activeBad)
open LateAuxiliaryParentExchange (Parent)
open LateAuxiliaryIncomingBudget (active)
open AuxiliaryRowRecurrence (term termEq)
open AuxiliaryScheduleBounds (intervalPrimes splitPrimes disjointPrimes octaveSum)
open AuxiliaryChildDebit (childMass massNonneg)
open scoped Classical Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 11500000
set_option maxRecDepth 30000
local instance {k : ℕ} (p : Parent k) : Fact p.val.Prime := ⟨(mem_filter.mp p.property).2⟩
local instance {k : ℕ} (p : Parent k) : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
local instance {j N : ℕ} {R : Row} (q : Child j R N) : Fact q.val.Prime := ⟨(childData q).1⟩

def total {n : ℕ} (j N cap : ℕ) (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (a : State) :=
  ∑l∈intervalPrimes (baseCut j N) cap,term (M:=fieldHeight j N) u f a l

theorem childEq {j N n : ℕ} (R : Row) (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (a : State) :
    total j N (childAt j R N) u f a=LateAuxiliaryRecurrenceWeights.mass (j:=j) (N:=N) R u f a := by
  unfold total LateAuxiliaryRecurrenceWeights.mass
  change (∑q∈children j R N,term _ _ _ q)=_
  rw [show (univ : Finset (Child j R N))=(children j R N).attach from Finset.univ_eq_attach _,
    ←sum_attach (children j R N) (term (M:=fieldHeight j N) u f a)]
  exact sum_congr rfl (fun q _=>termEq u f a)

theorem carry {j N n : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (R : Row) (rs : List Row) (jp : 0<N.size)
    (cuts : baseCut j N≤childAt j R N ∧ childAt j R N≤parentAt j R N) :
    total j N (parentAt j R N) u f (status j N f jp (R::rs))=
      total j N (childAt j R N) u f (status j N f jp rs)+
        debited (j:=j) (N:=N) R u f (activeBad (j:=j) (N:=N) R jp f (status j N f jp rs)) := by
  unfold total
  rw [splitPrimes cuts.1 cuts.2,sum_union disjointPrimes]
  congr 1
  · apply sum_congr rfl
    intro l hl
    have curr := (mem_Ioc.mp (mem_filter.mp hl).1).2
    letI : Fact l.Prime := ⟨(mem_filter.mp hl).2⟩
    have eq : status j N f jp (R::rs) l=status j N f jp rs l := by
      funext Q r s xs
      simp only [status,if_pos curr]
    rw [termEq,termEq,AuxiliaryChildDebit.childMass,AuxiliaryChildDebit.childMass,eq]
  · have expLe : exponent j R N≤parentExp j R N := by
      by_contra! h
      exact not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) h)
        (show 2^exponent j R N≤2^parentExp j R N from (alphabetEq j R N).le.trans cuts.2)
    rw [←alphabetEq]
    change (∑l∈intervalPrimes (2^exponent j R N) (2^parentExp j R N),term _ _ _ _)=_
    rw [←octaveSum expLe]
    unfold debited active
    apply sum_congr rfl
    intro k hk₀
    rw [show (univ : Finset (Parent k))=(AuxiliaryIncomingReferenceBudget.band k).attach from
        Finset.univ_eq_attach _,
      ←sum_attach (AuxiliaryIncomingReferenceBudget.band k) (term (M:=fieldHeight j N) u f (status j N f jp (R::rs)))]
    apply sum_congr rfl
    intro l _
    have lo : childAt j R N<l.val := by
      have hk := (mem_filter.mp l.property).1
      have u := (mem_Ioc.mp hk).1
      have hK : exponent j R N≤k := (mem_Ico.mp hk₀).1
      exact (alphabetEq j R N).symm.le.trans_lt ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hK).trans_lt u)
    letI : Fact l.val.Prime := ⟨(mem_filter.mp l.property).2⟩
    rw [termEq (l:=l.val) u f]
    have phase : status j N f jp (R::rs) l.val=activeBad (j:=j) (N:=N) R jp f (status j N f jp rs) l.val := by
      funext Q r s xs
      simp only [status,if_neg (not_le_of_gt lo),activeBad]
    unfold AuxiliaryChildDebit.childMass
    rw [phase]
    have eq :
        (fun Q r (s : ZMod l.val) xs=>if activeBad (j:=j) (N:=N) R jp f (status j N f jp rs) l.val Q r s xs
          then (1:ℝ)/(l.val:ℝ) else 0)=
        (fun Q r (s : ZMod l.val) xs=>(1/(l.val:ℝ))*
          (if activeBad (j:=j) (N:=N) R jp f (status j N f jp rs) l.val Q r s xs then 1 else 0)) := by
      funext Q r s xs
      split <;> simp
    rw [eq,scaleOnMarks]
    ring

def across {j N n : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (jp : 0<N.size) (rows : List Row) :=
  total j N (headCap j N rows) u f (status j N f jp rows)

theorem nil {j N n : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (jp : 0<N.size) :
    across (j:=j) u f jp []=0 := by
  unfold across total headCap
  apply sum_eq_zero
  intro q hq
  exact False.elim ((not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hq).1).2) (mem_Ioc.mp (mem_filter.mp hq).1).1)

theorem nonneg {j N n : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (jp : 0<N.size)
    (rs : List Row) : 0≤across (j:=j) u f jp rs := by
  unfold across total
  apply sum_nonneg
  intro l hl
  letI : Fact l.Prime := ⟨(mem_filter.mp hl).2⟩
  rw [termEq]
  exact div_nonneg (massNonneg u f (status j N f jp rs l)) (Nat.cast_nonneg _)

theorem step {j N n : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (jp : 0<N.size)
    (R : Row) (rs : List Row) (chain : ClosedLinks j R rs)
    (cuts : baseCut j N≤childAt j R N ∧ childAt j R N≤parentAt j R N)
    (cost : debited (j:=j) (N:=N) R u f (activeBad (j:=j) (N:=N) R jp f (status j N f jp rs))≤
      factor N*(seed N+sqrt (LateAuxiliaryRecurrenceWeights.mass (j:=j) (N:=N) R u f (status j N f jp rs)))) :
    across (j:=j) u f jp (R::rs)≤across (j:=j) u f jp rs+factor N*(seed N+sqrt (across (j:=j) u f jp rs)) := by
  have restEq : total j N (childAt j R N) u f (status j N f jp rs)=across (j:=j) u f jp rs := by
    rw [capMatch N chain]
    rfl
  unfold across
  change total j N (parentAt j R N) u f (status j N f jp (R::rs))≤_
  rw [carry u f R rs jp cuts,restEq]
  rw [←childEq,restEq] at cost
  exact add_le_add_right cost _

end LateAuxiliaryFiniteRecurrence
set_option linter.hashCommand false in
#print axioms LateAuxiliaryFiniteRecurrence.carry
set_option linter.hashCommand false in
#print axioms LateAuxiliaryFiniteRecurrence.step
