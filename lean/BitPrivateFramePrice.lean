module

public import BitPrivateFrameInput
public import LateInternalGatePrices

@[expose] public section

/-! A completed cursor carries the counters for the work it reached.
Terminal rejection keeps its charge. -/
namespace BitPrivateFramePrice

open FifthRecursiveSourceTransaction (Result)
open AuxiliaryExecutedCounters (Calls)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open SmallFactorStreamedTrials (Input ret thenRead transform)
open BitPrivateFrameInput (drive charge)
set_option maxHeartbeats 750000

private theorem flag_bound (b : Bool) : CommonField.flag b ≤ 1 := by
  cases b <;> decide

private theorem charge_bounds {N : ℕ} (z : Result N Unit) :
    (charge z).raw = 1 ∧ (charge z).algebraic ≤ 1 ∧ (charge z).candidates ≤ 1 :=
  ⟨rfl, flag_bound _, flag_bound _⟩

theorem completed_bounds {N : ℕ} (once : Input (Result N Unit)) (raw alg cand : ℕ)
    (bits tail : List Bool) (out : Calls × Outcome N Word)
    (seen : drive once raw alg cand bits = some (out, tail)) :
    out.1.raw ≤ raw ∧ out.1.algebraic ≤ alg ∧ out.1.candidates ≤ cand ∧
      (0 < raw → 0 < alg → 0 < cand → 0 < out.1.raw) := by
  induction raw generalizing alg cand bits tail out with
  | zero =>
    have eq := congrArg Prod.fst (Option.some.inj seen)
    dsimp only at eq
    subst out
    simp [BitPrivateFrameInput.zeroCalls]
  | succ raw ih =>
    cases alg with
    | zero =>
      have eq := congrArg Prod.fst (Option.some.inj seen)
      dsimp only at eq
      subst out
      simp [BitPrivateFrameInput.zeroCalls]
    | succ alg =>
      cases cand with
      | zero =>
        have eq := congrArg Prod.fst (Option.some.inj seen)
        dsimp only at eq
        subst out
        simp [BitPrivateFrameInput.zeroCalls]
      | succ cand =>
        cases next : once bits with
        | none => simp [drive, thenRead, next] at seen
        | some hit =>
          rcases hit with ⟨z, rest⟩
          obtain ⟨hr, ha, hc⟩ := charge_bounds z
          by_cases failed : z.outcome.failedFlag = true
          · simp only [drive, thenRead, next, if_pos failed, transform] at seen
            cases later : drive once raw (alg+1-(charge z).algebraic)
                (cand+1-(charge z).candidates) rest with
            | none => simp [thenRead, later] at seen
            | some returned =>
              rcases returned with ⟨⟨charged, reply⟩, spare⟩
              obtain ⟨rr, ra, rc, _⟩ := ih _ _ _ _ _ later
              simp only [thenRead, later, ret] at seen
              have eq := congrArg Prod.fst (Option.some.inj seen)
              dsimp only at eq rr ra rc
              subst out
              dsimp only [Calls.add]
              omega
          · simp only [drive, thenRead, next, if_neg failed, ret] at seen
            have eq := congrArg Prod.fst (Option.some.inj seen)
            dsimp only at eq
            subst out
            dsimp only
            omega

structure StageRates where
  rankAndRational : ℕ
  algebraic : ℕ
  candidate : ℕ

def StageRates.total (r : StageRates) (c : Calls) : ℕ :=
  r.rankAndRational*c.raw + r.algebraic*c.algebraic + r.candidate*c.candidates

theorem rates_from_visits {N : ℕ} (once : Input (Result N Unit)) (r : StageRates)
    (raw alg cand : ℕ) (bits tail : List Bool) (out : Calls × Outcome N Word)
    (seen : drive once raw alg cand bits = some (out, tail)) :
    r.total out.1 ≤ r.total ⟨raw, alg, cand⟩ := by
  obtain ⟨hr, ha, hc, _⟩ := completed_bounds once raw alg cand bits tail out seen
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_left _ ha))
    (Nat.mul_le_mul_left _ hc)

theorem rejected_debit {N : ℕ} (once : Input (Result N Unit)) (r : StageRates)
    (raw alg cand : ℕ) (bits tail : List Bool) (u : Calls)
    (seen : drive once (raw+1) (alg+1) (cand+1) bits = some ((u, .failed), tail)) :
    r.rankAndRational ≤ r.total u := by
  have own : 1 ≤ u.raw :=
    (completed_bounds once _ _ _ bits tail _ seen).2.2.2 (by omega) (by omega) (by omega)
  unfold StageRates.total
  calc
    _ = r.rankAndRational*1 := (Nat.mul_one _).symm
    _ ≤ r.rankAndRational*u.raw := Nat.mul_le_mul_left _ own
    _ ≤ _ := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

end BitPrivateFramePrice

set_option linter.hashCommand false in
#print axioms BitPrivateFramePrice.completed_bounds
