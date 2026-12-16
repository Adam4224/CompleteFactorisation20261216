module

public import LateInternalPhysicalExchange

@[expose] public section

/-! Astra 6.2. A failed native parent slot is charged either to its
own test or to the lost candidate incidences in the actual rounded
child pool. The inherited charge is then exchanged on the same tape. -/
noncomputable section
namespace LateInternalPhysicalDebit

open Filter Real Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainIncoming NativeLateMainSchedule LateInternalGeometry
open MainParentChildIncidences FifthIncomingPublic
open LateInternalOctaveNormalization LateInternalPhysicalIncidence LateInternalPhysicalExchange
open MainPrivateGenusLimit (Rough)
open scoped Classical BigOperators Topology

set_option maxHeartbeats 6500000
set_option maxRecDepth 18000

def clean {k N n : ℕ} (e : ℕ) (bad : Bad k N)
    (f : FieldIncidences.Form (n+2)) (Q r : ℕ) (xs : List (Option ℤ)) (p : ℕ)
    (s : ZMod p) : Finset (ℕ×ℕ) :=
  DescendantRecurrence.clean (tapeForm Q r f xs)
    (carrier (y N) (M N) (width k N e) Q r) (2^cut k N e) p s.val
    (children k N e) (badNat e bad Q r xs)

def failed {k N n : ℕ} (e : ℕ) (bad : Bad k N)
    (f : FieldIncidences.Form (n+2)) (Q r : ℕ) (xs : List (Option ℤ)) (p : ℕ)
    (s : ZMod p) (O : Prop) (μ : ℝ) : Prop :=
  IsUnit (Q:ZMod N) ∧ marked Q r f s xs ∧
    (O ∨ ((clean e bad f Q r xs p s).card:ℝ)<μ/4)

theorem parent {k N n p : ℕ} [Fact p.Prime] (e : ℕ) (bad : Bad k N)
    (f : FieldIncidences.Form (n+2)) (Q : ℕ) (hQ : Q∈fieldPrimes (M N))
    (r : ℕ) (hr : r∈offsets (M N))
    (xs : List (Option ℤ)) (len : xs.length=n+2)
    (s : ZMod p) (O : Prop) (μ c : ℝ) (cp : 0<c)
    (referencePos : 0<ownReference k N e p)
    (reference : IsUnit (Q:ZMod N) → marked Q r f s xs → ¬O →
      c*ownReference k N e p≤μ ∧
        μ/2≤LateInternalCountError.observed k N e .ordinary f Q r s xs) :
    (if failed e bad f Q r xs p s O μ then 1/(p:ℝ) else 0)≤
      (if IsUnit (Q:ZMod N) ∧ marked Q r f s xs ∧ O then 1/(p:ℝ) else 0)+
      (4/c)*(if IsUnit (Q:ZMod N) ∧ marked Q r f s xs then
        coefficient k N e p*debt e bad f Q r xs p s else 0) := by
  by_cases m : IsUnit (Q:ZMod N) ∧ marked Q r f s xs
  · have uq := m.1
    have mp := m.2
    let S := carrier (y N) (M N) (width k N e) Q r
    let F := tapeForm Q r f xs
    let Y := 2^cut k N e
    have pn : 0<p := (Fact.out : p.Prime).pos
    have nz : 0<(p:ℝ) := Nat.cast_pos.mpr pn
    have dz : 0≤debt e bad f Q r xs p s := by
      unfold debt
      refine sum_nonneg (fun l _=>sum_nonneg (fun t _=>?_))
      split
      · unfold occurrences
        exact Nat.cast_nonneg _
      · exact le_rfl
    have cz := coefficientNonneg k N e p
    have az : 0≤4/c := div_nonneg (by norm_num) cp.le
    have pay := mul_nonneg az (mul_nonneg cz dz)
    simp only [failed,if_pos m,uq,mp,true_and,if_true]
    by_cases ob : O
    · simpa only [ob,true_or,if_true,le_add_iff_nonneg_right] using pay
    have rd := reference uq mp ob
    rw [candidates k N e f Q hQ r hr s xs len mp,if_pos uq] at rd
    simp only [ob,false_or,if_false,zero_add]
    split
    next low =>
      have loss := DescendantRecurrence.lost F S Y p s.val (children k N e) (badNat e bad Q r xs)
      change ((FieldIncidences.candidates F S Y p s.val).card:ℝ)≤
        ((clean e bad f Q r xs p s).card:ℝ)+debt e bad f Q r xs p s at loss
      have amount : c*ownReference k N e p/4≤debt e bad f Q r xs p s := by
        linarith only [rd.1,rd.2,low,loss]
      have id : (4/c)*(coefficient k N e p*(c*ownReference k N e p/4))=1/(p:ℝ) := by
        unfold coefficient
        field_simp [nz.ne',cp.ne',referencePos.ne'] <;> ring
      exact id.symm.le.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left amount cz) az)
    next => exact pay
  · by_cases uq : IsUnit (Q:ZMod N)
    · have mp : ¬marked Q r f s xs := fun h=>m ⟨uq,h⟩
      simp only [failed,uq,mp,true_and,false_and,if_false,zero_add,mul_zero,le_rfl]
    · simp only [failed,uq,false_and,if_false,zero_add,mul_zero,le_rfl]

end LateInternalPhysicalDebit
