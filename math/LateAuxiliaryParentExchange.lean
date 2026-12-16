module

public import LateAuxiliaryParentLoss
public import AuxiliaryCleanInternal

@[expose] public section

/-! Astra 6.2. Reindex the actual late parent losses by their admissible
child mark, preserving the original field and word under the child mask. -/
noncomputable section
namespace LateAuxiliaryParentExchange
open Finset Real FifthIncoming FifthIncomingPublic LateAuxiliarySchedule
open LateAuxiliaryExecutionCounts 
open LateAuxiliaryExecutedTree (children Child childData)
open LateAuxiliaryIncomingBudget (parentWeight sourceWeight own)
open AuxiliaryIncomingReferenceBudget (band)
open LateAuxiliaryIncomingDebit (bandIncidence taggedIncidence incidence)
open LateAuxiliaryParentLoss (weightedLoss)
open AuxiliaryCleanTape (rangeSum)
open MainParentChildIncidences (tapeForm)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 21000

abbrev Parent (k : ℕ) := (band k : Type)

local instance {k : ℕ} (l : Parent k) : NeZero l.val := ⟨(mem_filter.mp l.property).2.ne_zero⟩
local instance {j N : ℕ} {R : Row} (q : Child j R N) : Fact q.val.Prime := ⟨(childData q).1⟩

def inherited {n : ℕ} (j N : ℕ) (R : Row) (J : Finset ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : State) (Q r : ℕ) (xs : List (Option ℤ)) :=
  ∑q : Child j R N,∑s : ZMod q.val,if marked Q r (f Q r) s xs then
    if bad q.val Q r s xs then ∑k∈J,bandIncidence j N R k f Q r s xs else 0
  else 0

def inheritedSource {n : ℕ} (j N : ℕ) (R : Row) (p : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : State) (Q r : ℕ) (xs : List (Option ℤ)) :=
  ∑q : Child j R N,∑s : ZMod q.val,if marked Q r (f Q r) s xs then
    if bad q.val Q r s xs then taggedIncidence j N R p f Q r s xs else 0
  else 0

theorem sumChildren {j N Q r : ℕ} {R : Row} (bad : State) (xs : List (Option ℤ)) (F : ℕ→ℕ→ℝ) :
    (∑q∈children j R N,∑t∈range q,if bad q Q r (t:ZMod q) xs then F q t else 0)=
    ∑q : Child j R N,∑t : ZMod q.val,if bad q.val Q r t xs then F q.val t.val else 0 := by
  rw [show (univ : Finset (Child j R N))=(children j R N).attach from Finset.univ_eq_attach _,
    ←sum_attach (children j R N) (fun q=>∑t∈range q,if bad q Q r (t:ZMod q) xs then F q t else 0)]
  apply sum_congr rfl
  intro q _
  rw [←rangeSum]
  apply sum_congr rfl
  intro t ht
  rw [ZMod.val_natCast_of_lt (mem_range.mp ht)]

private theorem swap {ι α : Type*} {β : α→Type*} [Fintype α] [∀a,Fintype (β a)]
    (S : Finset ι) (g : ι→(a : α)→β a→ℝ) :
    (∑i∈S,∑a,∑b,g i a b)=∑a,∑b,∑i∈S,g i a b := by
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact sum_comm

theorem parentSum (k : ℕ) (g : ℕ→ℕ→ℝ) :
    (∑l : Parent k,∑s : ZMod l.val,g l.val s.val)=
      ∑l∈band k,∑t∈range l,g l t := by
  rw [show (univ : Finset (Parent k))=(band k).attach from Finset.univ_eq_attach _]
  rw [←sum_attach (band k) (fun l=>∑t∈range l,g l t)]
  apply sum_congr rfl
  intro l _
  rw [←rangeSum]
  apply sum_congr rfl
  intro t ht
  rw [ZMod.val_natCast_of_lt (mem_range.mp ht)]

theorem weightNonneg (j : ℕ) (R : Row) (N l p : ℕ) : 0≤own j R N l p := by
  have m0 : 0≤LateAuxiliaryDensity.reference j R N l p := by
    unfold LateAuxiliaryDensity.reference AuxiliaryTaggedPopulation.reference
    positivity
  have r0 : 0≤LateAuxiliaryReciprocalDensity.scalar j R N l :=
    PhysicalPointTest.refNonneg (.ordinary (e:=LateAuxiliaryWindow.exponent j R N)) _ 1
  exact mul_nonneg m0 r0

theorem exchange {j N n Q r : ℕ} {R : Row} (J : Finset ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : State) (xs : List (Option ℤ)) (len : xs.length=n+2)
    (Qq : ∀q : Child j R N,Q.Coprime q.val) (Nq : ∀q : Child j R N,¬q.val∣N)
    (anchor : FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ)) :
    (∑k∈J,∑l : Parent k,∑s : ZMod l.val,if marked Q r (f Q r) s xs then
      weightedLoss j N Q r R (.internal l.val s) (f Q r) xs bad else 0)≤ inherited j N R J f bad Q r xs := by
  let F := tapeForm Q r (f Q r) xs
  let S₀ := carrier j N Q r R (.source 1)
  let X := fun l s q t=>if Q∣N then 0 else (FieldIncidences.X F S₀ (childAt j R N) l s q t:ℝ)
  let a := parentWeight j R N
  let U (l : ℕ) (s : ZMod l) (q : Child j R N) (t : ZMod q.val) :=
    if marked Q r (f Q r) s xs then
      if bad q.val Q r t xs then a l*X l s.val q.val t.val else 0
    else 0
  have shape (l : ℕ) (s : ZMod l) :
      (if marked Q r (f Q r) s xs then weightedLoss j N Q r R (.internal l s) (f Q r) xs bad else 0)=
      ∑q : Child j R N,∑t : ZMod q.val,U l s q t := by
    by_cases live : marked Q r (f Q r) s xs
    · rw [if_pos live]
      unfold weightedLoss
      have val (q t : ℕ) (ht : t∈range q) (hq : q∈children j R N) :
          incidence j N R 1 l s.val (fun _ _=>f Q r) Q r (t:ZMod q) xs=X l s.val q t := by
        letI : NeZero q := ⟨(childData (⟨q,hq⟩ : Child j R N)).1.ne_zero⟩
        unfold incidence
        rw [ZMod.val_natCast_of_lt (mem_range.mp ht)]
        rfl
      change a l*(∑q∈children j R N,∑t∈range q,
        if bad q Q r (t:ZMod q) xs then incidence j N R 1 l s.val (fun _ _=>f Q r) Q r (t:ZMod q) xs else 0)=_
      have choice : (∑q∈children j R N,∑t∈range q,
          if bad q Q r (t:ZMod q) xs then incidence j N R 1 l s.val (fun _ _=>f Q r) Q r (t:ZMod q) xs else 0)=
          ∑q∈children j R N,∑t∈range q,if bad q Q r (t:ZMod q) xs then X l s.val q t else 0 := by
        exact sum_congr rfl (fun q hq=>sum_congr rfl (fun t ht=>by rw [val q t ht hq]))
      rw [choice,sumChildren bad xs (X l s.val),mul_sum]
      simp_rw [U,if_pos live,mul_sum,mul_ite,mul_zero]
    · simp [U,live]
  simp_rw [shape]
  have commute :
      (∑k∈J,∑l : Parent k,∑s : ZMod l.val,∑q : Child j R N,∑t : ZMod q.val,U l.val s q t)=
      ∑q : Child j R N,∑t : ZMod q.val,∑k∈J,∑l : Parent k,∑s : ZMod l.val,U l.val s q t := by
    calc
      _ = ∑k∈J,∑l : Parent k,∑q : Child j R N,∑t : ZMod q.val,∑s : ZMod l.val,U l.val s q t :=
        sum_congr rfl (fun _ _=>sum_congr rfl (fun l _=>swap univ (fun s q t=>U l.val s q t)))
      _ = ∑k∈J,∑q : Child j R N,∑t : ZMod q.val,∑l : Parent k,∑s : ZMod l.val,U l.val s q t :=
        sum_congr rfl (fun k _=>swap (univ : Finset (Parent k)) (fun l q t=>∑s : ZMod l.val,U l.val s q t))
      _ = _ := swap J (fun k q t=>∑l : Parent k,∑s : ZMod l.val,U l.val s q t)
  rw [commute]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro t _
  have each (k : ℕ) (l : Parent k) (s : ZMod l.val) :
      U l.val s q t≤ if marked Q r (f Q r) t xs then if bad q.val Q r t xs then
        a l.val*X l.val s.val q.val t.val else 0 else 0 := by
    by_cases h : marked Q r (f Q r) s xs
    · by_cases H : marked Q r (f Q r) t xs
      · simp only [U,if_pos h,if_pos H,le_refl]
      · have zero : X l.val s.val q.val t.val=0 := by
          by_cases div : Q∣N
          · exact if_pos div
          change (if Q∣N then 0 else _) = _
          rw [if_neg div]
          by_contra nz
          have pos : 0<FieldIncidences.X F S₀ (childAt j R N) l.val s.val q.val t.val :=
            Nat.cast_pos.mp (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm nz))
          have full := ((FifthIncomingDebit.markSupport (f Q r) s h.1 len).mp h).1
          exact H (AuxiliaryActualIncidence.completeChild (f Q r) S₀ (childAt j R N) s.val t xs len full
            (Qq q) (Nq q) anchor pos)
        simp only [U,if_pos h,if_neg H,zero,mul_zero,ite_self,le_refl]
    · simp only [U,if_neg h]
      split
      · split
        · exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (weightNonneg j R N l.val 1)))
            (by dsimp only [X]; split <;> positivity)
        · exact le_rfl
      · exact le_rfl
  apply (sum_le_sum (fun k _=>sum_le_sum (fun l _=>sum_le_sum (fun s _=>each k l s)))).trans_eq
  by_cases h : marked Q r (f Q r) t xs
  · by_cases H : bad q.val Q r t xs
    · simp only [if_pos h,if_pos H]
      apply sum_congr rfl
      intro k _
      unfold bandIncidence
      exact parentSum k (fun l s=>a l*X l s q.val t.val)
    · simp only [if_pos h,if_neg H,sum_const_zero]
  · simp only [if_neg h,sum_const_zero]

theorem sourceExchange {j N n Q r p : ℕ} {R : Row}
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (bad : State) (xs : List (Option ℤ)) (len : xs.length=n+2)
    (done : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (Qq : ∀q : Child j R N,Q.Coprime q.val) (Nq : ∀q : Child j R N,¬q.val∣N)
    (anchor : FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ)) :
    weightedLoss j N Q r R (.source p) (f Q r) xs bad=inheritedSource j N R p f bad Q r xs := by
  let F:=tapeForm Q r (f Q r) xs
  let A:=carrier j N Q r R (.source p)
  let X:=fun q t=>if Q∣N then 0 else (FieldIncidences.X F A (childAt j R N) 1 0 q t:ℝ)
  have val (q t : ℕ) (ht : t∈range q) (hq : q∈children j R N) :
      incidence j N R p 1 0 (fun _ _=>f Q r) Q r (t:ZMod q) xs=X q t := by
    letI : NeZero q := ⟨(childData (⟨q,hq⟩ : Child j R N)).1.ne_zero⟩
    unfold incidence
    rw [ZMod.val_natCast_of_lt (mem_range.mp ht)]
    rfl
  let a:=sourceWeight j R N p
  have shape : weightedLoss j N Q r R (.source p) (f Q r) xs bad=
      a*(∑q∈children j R N,∑t∈range q,if bad q Q r (t:ZMod q) xs then X q t else 0) := by
    unfold weightedLoss
    simp only [AuxiliaryExecutedFrame.Mode.parent,AuxiliaryExecutedFrame.Mode.tag,phase,Nat.cast_one,one_mul,
      LateAuxiliaryIncomingBudget.sourceWeight,ZMod.val_zero]
    apply congrArg (fun u : ℝ =>(1/own j R N 1 p)*u)
    exact sum_congr rfl (fun q hq=>sum_congr rfl (fun t ht=>by erw [val q t ht hq]))
  rw [shape,sumChildren bad xs X,mul_sum]
  apply sum_congr rfl
  intro q _
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases mark : marked Q r (f Q r) t xs
  · simp only [inheritedSource,if_pos mark,taggedIncidence,mul_ite,mul_zero]
    rfl
  · have zero : X q.val t.val=0 := by
      by_cases nonunit : Q∣N
      · exact if_pos nonunit
      change (if Q∣N then 0 else _)=_
      rw [if_neg nonunit]
      by_contra nz
      have pos : 0<FieldIncidences.X F A (childAt j R N) 1 0 q.val t.val :=
        Nat.cast_pos.mp (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm nz))
      exact mark (AuxiliaryActualIncidence.completeChild (f Q r) A (childAt j R N) 0 t xs len done
        (Qq q) (Nq q) anchor pos)
    simp only [inheritedSource,if_neg mark,zero,ite_self,mul_zero]

end LateAuxiliaryParentExchange
set_option linter.hashCommand false in
#print axioms LateAuxiliaryParentExchange.exchange

set_option linter.hashCommand false in
#print axioms LateAuxiliaryParentExchange.sourceExchange
