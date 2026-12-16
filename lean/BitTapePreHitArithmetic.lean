module

public import BitTapePreHitPrefix

@[expose] public section

/-! Arithmetic characterizations of both deterministic exits. -/
namespace BitTape.PreHit
open SmallFactorStreamedTrials
open SmallFactorPreparation (power trialDivisor)
open SmallFactorBranch (Divisor)
open BitDirectJoinedPaidAttempt (pre)
open BitCantorBudgetedTrial (execute)
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 12000
variable {N k n : ℕ} {w t : List Bool}

open GuardedCantorArithmetic (proper)

theorem trial_iff {N z : ℕ} :
    (trialDivisor N z).isSome=true ↔ ∃ p,1<p ∧ p<N ∧ p∣N ∧ p≤z := by
  constructor
  · intro ok
    by_contra no
    have miss : trialDivisor N z=none := by
      apply (SmallFactorPreparation.findSome_none _ _).mpr
      intro p hp
      obtain ⟨_,le⟩ := lt_min_iff.mp (List.mem_range.mp hp)
      have absent : ¬proper N p := fun q=>no ⟨p,q.1,q.2.1,q.2.2,by omega⟩
      simp only [dite_eq_right absent]
    rw [miss] at ok
    contradiction
  · rintro ⟨p,hp,lt,dv,le⟩
    cases e : trialDivisor N z with
    | some _ => rfl
    | none => exact (Nat.not_lt_of_le le (SmallFactorPreparation.noTrial e ⟨hp,lt,dv⟩)).elim

theorem power_iff :
    (power N).isSome=true ↔ ∃ b k,2≤b ∧ b<N ∧ 2≤k ∧ k<N.size ∧ b^k=N := by
  constructor
  · intro ok
    cases e : power N with
    | none => rw [e] at ok;contradiction
    | some a =>
      have h : 2^a.exponent < 2^N.size :=
        (Nat.pow_le_pow_left a.base_ge _).trans_lt (by rw [a.eqn];exact Nat.lt_size_self _)
      exact ⟨a.base,a.exponent,a.base_ge,a.base_lt,a.exponent_ge,
        (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h,a.eqn⟩
  · rintro ⟨b,l,hb,_,hl,_,e⟩
    cases h : power N with
    | some _ => rfl
    | none => exact (SmallFactorPreparation.noPower h b l hb hl e.symm).elim

theorem arithmetic (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (big : 1<N) {d : Divisor N} (ok : pre rh grh N pos w=some (some d,t)) :
    (∃ b k,2≤b ∧ b<N ∧ 2≤k ∧ k<N.size ∧ b^k=N) ∨
    (∃ p,1<p ∧ p<N ∧ p∣N ∧ p≤z N) ∨
    (∃ i<trials N, ∃ a,packet N (slice N i w)=some (a,[]) ∧
      (execute N (z N) pos big a).isSome=true) := by
  rw [←power_iff,←trial_iff,←hit_iff]
  exact pre_success rh grh pos big ok

end BitTape.PreHit
#print axioms BitTape.PreHit.arithmetic
