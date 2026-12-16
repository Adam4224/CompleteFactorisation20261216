module

public import BitYScalarContinue
public import BitYScalarFinal
import all BitPublicBackendReserve

@[expose] public section

/-! Budget the whole replacement scalar continuation on the actual
backend frame after a public row result. -/
namespace BitYScalar
open BitXCode BitYCost BitYBackend Filter
open BitPublicBackendReserve (budget publicBudget public_ceiling selectWidth scalarPrice scalar_ceiling columnWidth)
open BitPublicFinalClock (foldRun finish)
open LateAuxiliarySchedule (base)
open private absolute_fit absolute_length column_fit scalar_mono from BitPublicBackendReserve

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

variable {k N : ℕ} (z : Final k N)

def priorCharge : ℕ :=
  let _ := z.call.nz
  let rows := z.call.rows+1
  64*(rows+z.call.payload.length+1) +
    (BitPublicBackendClock.runRows 0 z.call.archive z.call.F z.call.ids).2 +
    128*(z.call.ids.length+1)*(rows+1)

def scalarAllowance := allowance z + continueTailCost N 0 (total z) (total z) + 120

theorem prior_charge_le : priorCharge z≤total z := by
  let _ := z.call.nz
  have b := public_ceiling 0 z.call.archive z.call.F z.call.ids
  unfold BitYBackend.Call.ids at b
  unfold priorCharge total budget BitYBackend.Call.rows BitYBackend.Call.ids
  simp only [Nat.zero_add,Nat.mul_one]
  omega

theorem fold_debit_le :
    (foldRun 0 z.start (ids z) z.scalars).2 ≤ total z := by
  have wi : ∀ q∈ids z,q.size≤width z := absolute_fit _ _ _
  have wr : ∀ q∈z.scalars,q.1.size≤width z :=
    fun q h => (column_fit 0 z.scalars q h).trans (le_max_right _ _)
  have small := scalar_ceiling 0 (width z) z.start (ids z) z.scalars wi wr
  have larger := scalar_mono 0 N (ids z).length z.call.ids.length z.scalars.length
    (width z) (absolute_length _ _)
  have cap : scalarPrice 0 N z.call.ids.length z.scalars.length (width z) ≤ total z := by
    unfold total budget BitYBackend.Call.ids width
    dsimp only
    omega
  exact small.trans (larger.trans cap)

theorem tail_paid {prior debit : ℕ} (p : prior≤total z) (d : debit≤total z) :
    continueTailCost N 0 prior debit ≤ continueTailCost N 0 (total z) (total z) := by
  have u := Nat.size_le_size p
  have v := Nat.size_le_size d
  have w := Nat.size_le_size (Nat.add_le_add p d)
  unfold continueTailCost
  gcongr

theorem continue_final (r : ZMod N)
    (hit : let _ := z.call.nz
      (BitPublicBackendClock.runRows 0 z.call.archive z.call.F z.call.ids).1=.row r)
    {is rs : T} (hi : RL RN (ids z) is) (hr : RScalarRows N z.scalars rs) (ρ : T) :
    let _ := z.call.nz
    Within continueCode (.pair (continuationInput 0 z.start (priorCharge z) r is rs) ρ)
      (finishTree (finish 0 z.call.archive z.call.F z.start z.scalars z.call.payload))
      (scalarAllowance z*(total z+1)) := by
  let _ := z.call.nz
  have wi : ∀ q∈ids z,q.size≤width z := absolute_fit _ _ _
  have wr : ∀ q∈z.scalars,q.1.size≤width z :=
    fun q h => (column_fit 0 z.scalars q h).trans (le_max_right _ _)
  have work := continuation_counted (A:=0) (prior:=priorCharge z) (start:=z.start) r hi hr wi wr ρ
  have outcome := continue_source 0 z.start z.call.archive z.call.F z.scalars z.call.payload r hit
  change finishTree (finish 0 z.call.archive z.call.F z.start z.scalars z.call.payload) =
    continueTree 0 z.start (priorCharge z) r (ids z) z.scalars at outcome
  dsimp only
  rw [outcome]
  have fold := fold_payment z
  have f := (Nat.le_add_right _ 65).trans fold
  have ar := tail_paid z (prior_charge_le z) (fold_debit_le z)
  have b := Nat.le_mul_of_pos_right (continueTailCost N 0 (total z) (total z)) (Nat.succ_pos (total z))
  have c := Nat.le_mul_of_pos_right 120 (Nat.succ_pos (total z))
  refine work.mono ?_
  unfold scalarAllowance
  simp only [Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add f (ar.trans b)) c

theorem scalar_allowance_rate {X : ℕ→Type} (late : 15≤k)
    (value : ∀ N, X N→Final k N)
    (start : Rate 0 (fun N x => (value N x).start.size)) :
    Rate 0 (fun N x => scalarAllowance (value N x)) := by
  have size := ((Final.price late).pull value).size
  exact (((final_allowance_rate late value start).add
    (continue_tail_rate (Rate.c (0:ℕ).size) size size))).add (Rate.c 120)

end
end BitYScalar

#print axioms BitYScalar.continue_final
