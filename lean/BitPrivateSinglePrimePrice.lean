module

public import BitPrivateSinglePrime
public import BitPrivateFramePrice

@[expose] public section

/-! Attach the printed numerical work allowance to the actual stopped
single-prime execution. The charged counters come from that execution,
including its rejected points, rather than from an independent book. -/
namespace BitPrivateSinglePrimePrice

open Filter Real IntegerInputScales
open SmallFactorStreamedTrials (Input transform)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open AuxiliaryExecutedCounters (Calls)
open BitScreenArithmeticGenusPrefix (Trial ExactTrial)
open BitPrivateFramePrice (StageRates)
open LateInternalGatePrices (genus elliptic)
open LateInternalChargedWork (poly)
open scoped Topology
set_option maxHeartbeats 1200000

def rates (N C d childBudget : ℕ) (cfg : BitPrivateTopInput.Params) : StageRates :=
  let word := poly N C d
  ⟨word * genus cfg.rational,
    word * (genus cfg.base + elliptic cfg.target),
    word + (N.size+1) * childBudget⟩

def metered (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (g : Trial)
    (N p Q r C d childBudget : ℕ) (i : Fin 5) (cfg : BitPrivateTopInput.Params)
    (S : BitPrivateRecursiveInput.Schedule) {n : ℕ} (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) : Input (ℕ × Outcome N Word) :=
  transform (BitPrivateSinglePrime.source rh grh g N p Q r i cfg S f xs bad)
    (fun z => ((rates N C d childBudget cfg).total z.1,z.2))

theorem same_path (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (g : Trial)
    (N p Q r C d childBudget : ℕ) (i : Fin 5) (cfg : BitPrivateTopInput.Params)
    (S : BitPrivateRecursiveInput.Schedule) {n : ℕ} (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) (bits tail : List Bool) (paid : ℕ) (out : Outcome N Word)
    (hit : metered rh grh g N p Q r C d childBudget i cfg S f xs bad bits = some ((paid,out),tail)) :
    ∃ c : Calls, BitPrivateSinglePrime.source rh grh g N p Q r i cfg S f xs bad bits =
      some ((c,out),tail) ∧ paid = (rates N C d childBudget cfg).total c ∧
      c.raw ≤ cfg.raw ∧ c.algebraic ≤ cfg.algebraic ∧ c.candidates ≤ cfg.candidates ∧
      (0 < cfg.raw → 0 < cfg.algebraic → 0 < cfg.candidates → 0 < c.raw) := by
  cases hs : BitPrivateSinglePrime.source rh grh g N p Q r i cfg S f xs bad bits with
  | none => simp [metered, transform, SmallFactorStreamedTrials.thenRead, hs] at hit
  | some reply =>
    rcases reply with ⟨⟨c, answer⟩, stop⟩
    simp only [metered, transform, SmallFactorStreamedTrials.thenRead, SmallFactorStreamedTrials.ret,
      hs, Option.some.injEq, Prod.mk.injEq] at hit
    rcases hit with ⟨⟨paidEq,rfl⟩,rfl⟩
    refine ⟨c,rfl,paidEq.symm,?_⟩
    unfold BitPrivateSinglePrime.source BitPrivateTopInput.run at hs
    exact BitPrivateFramePrice.completed_bounds _ _ _ _ _ _ _ hs

theorem charge_within (k N C d childBudget : ℕ) (i : Fin 5) (c : Calls)
    (children : (childBudget:ℝ) ≤ exp ((958/1000:ℝ)*H N)) :
    ((rates N C d childBudget (BitPrivateTopInput.reference k N i)).total c : ℝ) ≤
      LateMainSourceWork.chargeAmount k N C d i c := by
  simp only [rates,StageRates.total,BitPrivateTopInput.reference,LateMainSourceWork.chargeAmount,
    LatePrivateCutoffs.base_eq, ←NativeLateMainSchedule.terminal]
  push_cast
  have product : ((childBudget:ℝ) * ((N.size:ℝ)+1) * c.candidates) ≤
      exp ((958/1000:ℝ)*H N) * ((N.size:ℝ)+1) * c.candidates := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right children (by positivity)) (by positivity)
  calc
    _ = (poly N C d:ℝ)*((c.raw:ℝ)*genus (FifthIncomingNormalization.y N)+
        (c.algebraic:ℝ)*(genus (2^LateInternalGeometry.lower k N)+
          elliptic (NativeLateMainSchedule.childCeiling k N i))+(c.candidates:ℝ)) +
        ((childBudget:ℝ) * ((N.size:ℝ)+1) * c.candidates) := by ring
    _ ≤ (poly N C d:ℝ)*((c.raw:ℝ)*genus (FifthIncomingNormalization.y N)+
        (c.algebraic:ℝ)*(genus (2^LateInternalGeometry.lower k N)+
          elliptic (NativeLateMainSchedule.childCeiling k N i))+(c.candidates:ℝ)) +
        (exp ((958/1000:ℝ)*H N) * ((N.size:ℝ)+1) * c.candidates) := add_le_add_right product _
    _ = _ := by ring

theorem path_bounded {k : ℕ} (late : 15 ≤ k) (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (g : Trial)
      (p Q r childBudget : ℕ) (i : Fin 5) {n : ℕ} (f : FieldIncidences.Form (n+2))
      (xs : List (Option ℤ)) (bad : ℤ) (bits tail : List Bool) (paid : ℕ) (out : Outcome N Word),
      (childBudget:ℝ) ≤ exp ((958/1000:ℝ)*H N) →
      metered rh grh g N p Q r C d childBudget i (BitPrivateTopInput.reference k N i)
        (BitPrivateRecursiveInput.reference k N) f xs bad bits = some ((paid,out),tail) →
      (paid:ℝ) ≤ exp ((960/1000:ℝ)*H N) := by
  filter_upwards [LateMainSourceWork.charged late C d] with N cap
  intro rh grh g p Q r childBudget i n f xs bad bits tail paid out sub hit
  obtain ⟨calls,_,rfl,raw,alg,cand,_⟩ := same_path rh grh g N p Q r C d childBudget i
    (BitPrivateTopInput.reference k N i) (BitPrivateRecursiveInput.reference k N) f xs bad bits tail paid out hit
  exact (charge_within k N C d childBudget i calls sub).trans (cap i calls raw alg cand)

theorem terminal_rejection (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (g : Trial)
    (N p Q r C d childBudget : ℕ) (i : Fin 5) (cfg : BitPrivateTopInput.Params)
    (S : BitPrivateRecursiveInput.Schedule) {n : ℕ} (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (bad : ℤ) (bits tail : List Bool) (paid : ℕ)
    (hr : 0 < cfg.raw) (ha : 0 < cfg.algebraic) (hc : 0 < cfg.candidates)
    (hit : metered rh grh g N p Q r C d childBudget i cfg S f xs bad bits = some ((paid,.failed),tail)) :
    (rates N C d childBudget cfg).rankAndRational ≤ paid := by
  obtain ⟨calls,_,rfl,_,_,_,reached⟩ := same_path rh grh g N p Q r C d childBudget i cfg S
    f xs bad bits tail paid .failed hit
  let r := rates N C d childBudget cfg
  have one : 1 ≤ calls.raw := reached hr ha hc
  change r.rankAndRational ≤ r.total calls
  unfold StageRates.total
  calc
    _ = r.rankAndRational*1 := (Nat.mul_one _).symm
    _ ≤ r.rankAndRational*calls.raw := Nat.mul_le_mul_left _ one
    _ ≤ _ := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

end BitPrivateSinglePrimePrice

set_option linter.hashCommand false in
#print axioms BitPrivateSinglePrimePrice.path_bounded
