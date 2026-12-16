module

public import MainPrivatePrintedEpochLimit
public import Batteries.Tactic.OpenPrivate
import all MainPrivateEpochSuccess

@[expose] public section

/-! Astra 6.2. The fixed public-tape comparison can be integrated
using the actual average failure conditional on each good shared
class. This keeps the order of the class and public-bit averages. -/
noncomputable section
namespace MainPrivatePublicTapeAverage
open Finset MainRoutedSchedule IntegerInputScales
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiPhysicalPrivateRow
open MainPrivateScreenReports MainPrivateStoppedDriver MainPrivateStoppedClassLaw
open MainPrivateJointSign MainPrivateEpochSuccess MainPrivatePrintedEpochLimit
open scoped Classical BigOperators
open private virtual_reach from MainPrivateEpochSuccess
set_option maxRecDepth 15500
set_option maxHeartbeats 2800000

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {Public FieldIndex Aux B Payload : Type*} [Fintype Public] {K Atom Probe : FieldIndex → Type*}
variable [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]

theorem printed_public_average {k : ℕ} (hK : cap (u*v)≤2^k) (cop : u.Coprime (3*v))
    (S : Finset (Reduced (u*v))) (pages : ℕ) (tapes : Public → PublicTapes u v Payload)
    (solver : Public → CheckedSolver (u:=u) (v:=v) (Payload:=Payload) (Aux:=Aux) (B:=B)
      (K:=K) (Atom:=Atom) (Probe:=Probe) (printedRaw (u*v)))
    (w : Public→ℝ) (wn : ∀ r,0≤w r) (total : (∑ r,w r)=1)
    (η δ ρ : ℝ) (valid : 0≤1-(δ+ρ))
    (fits : ¬MainPhysicalPrivateQuota.misses positive hK S η)
    (bounds : ∀ (j : Fin 5) p,Tagged (u*v) j p → p≤cutoff (u*v) j)
    (space : ∀ I,GoodShared S I → ((printedCaps (u*v) pages).rows:ℝ)<slotsMean hK S I)
    (native : ∀ I,GoodShared S I →
      rowDebit hK S I (printedCaps (u*v) pages).rows+((∑ j,windowDebit hK I j)+launchDebit hK I)≤δ)
    («public» : ∀ I,GoodShared S I →
      (∑ r,w r*physicalEventMass hK (publicFailure pages (tapes r) (solver r) S I))≤ρ) :
    Real.exp (-(η*H (u*v)))*(1-(δ+ρ))/2 ≤
      ∑ r,w r*physicalEventMass hK (fun t : Fin (printedRaw (u*v)+1)→Classes u v =>
        (verified (printedCaps (u*v) pages) (tapes r) (solver r) (t 0) (fun i=>t i.succ)).isSome) := by
  let Q := (1-(δ+ρ))/2
  have qnonneg : 0≤Q := div_nonneg valid (by norm_num)
  let V (r : Public) (I : Classes u v) : ℝ := physicalEventMass hK
    (fun t => (verified (printedCaps (u*v) pages) (tapes r) (solver r) I t).isSome)
  let F (r : Public) (I : Classes u v) : ℝ :=
    physicalEventMass hK (publicFailure pages (tapes r) (solver r) S I)
  have perShared (I : Classes u v) (good : GoodShared S I) : Q≤∑ r,w r*V r I := by
    have pointwise (r : Public) : (1-(δ+F r I))/2≤V r I := by
      have source := virtual_reach pages (tapes r) (solver r) hK S I bounds (space I good)
      have sign := fixed_shared (printedCaps (u*v) pages) (tapes r) (solver r) hK cop I
      have cost := add_le_add_left (native I good) (F r I)
      have lower := (sub_le_sub_left cost 1).trans source
      exact (div_le_div_of_nonneg_right lower (by norm_num)).trans sign
    have weighted := sum_le_sum (s:=Finset.univ)
      (fun r _ => mul_le_mul_of_nonneg_left (pointwise r) (wn r))
    have e : (∑ r,w r*((1-(δ+F r I))/2)) =
        ((∑ r,w r)*(1-δ)-(∑ r,w r*F r I))/2 := by
      calc
        _ = ∑ r,(w r*(1-δ)-w r*F r I)/2 := by
          apply sum_congr rfl
          intro r _
          ring
        _ = _ := by rw [←Finset.sum_div,sum_sub_distrib,←sum_mul]
    have external : (∑ r,w r*F r I)≤ρ := «public» I good
    rw [e,total,one_mul] at weighted
    exact le_trans (by dsimp only [Q]; linarith only [external]) weighted
  have integrate : Q*singleMass hK (GoodShared S)≤
      ∑ I : Classes u v,pointWeight hK I*(∑ r,w r*V r I) := by
    unfold singleMass
    rw [mul_sum]
    apply sum_le_sum
    intro I _
    by_cases good : GoodShared S I
    · simp only [if_pos good]
      change Q*pointWeight hK I≤_
      rw [mul_comm Q]
      exact mul_le_mul_of_nonneg_left (perShared I good) (pointWeight_nonneg hK I)
    · simp only [if_neg good,mul_zero]
      exact mul_nonneg (pointWeight_nonneg hK I)
        (sum_nonneg (fun r _ => mul_nonneg (wn r) (mass_nonneg hK _)))
  calc
    _ = Q*Real.exp (-(η*H (u*v))) := by dsimp only [Q]; ring
    _ ≤ Q*singleMass hK (GoodShared S) :=
      mul_le_mul_of_nonneg_left (stopped_pitch hK S η fits).1 qnonneg
    _ ≤ _ := integrate
    _ = _ := by
      have reindex (r : Public) :
          physicalEventMass hK (fun t : Fin (printedRaw (u*v)+1)→Classes u v =>
            (verified (printedCaps (u*v) pages) (tapes r) (solver r) (t 0) (fun i=>t i.succ)).isSome) =
            ∑ I,pointWeight hK I*V r I :=
        original_joint hK (fun I t => (verified (printedCaps (u*v) pages) (tapes r) (solver r) I t).isSome)
      simp_rw [reindex,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro I _
      change pointWeight hK I*(w r*V r I) = w r*(pointWeight hK I*V r I)
      ring

end MainPrivatePublicTapeAverage
