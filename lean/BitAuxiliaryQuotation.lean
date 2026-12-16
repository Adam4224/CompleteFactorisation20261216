module

public import BitAuxiliaryPaidMounted

@[expose] public section

/-! Astra 6.2. Numerical quotations for the reached auxiliary tree. A
quote for each frame covers every supported physical source. -/
namespace BitAuxiliaryQuotation

open BitAuxiliaryNumberSchedule (Schedule Frame)
open BitAuxiliaryPaidMounted (Covers frameAllowance childAllowance sourceAllowance)
open BitAuxiliaryPaidTrial (localAllowance countAllowance rankAllowance)
open BitPrivateBudgetedRank (width floorUnitPrice)
open LateAuxiliaryFloorRank (residue)
open AuxiliaryExecutedFrame (Mode)
open FifthPrintedStoppedSource (rawFromInverse)
open RoutedSourceTransaction (candidateCap)

set_option maxHeartbeats 6500000

def quote (fee N : ℕ) (S : Schedule) (R : Frame) : ℕ :=
  localAllowance fee N S.base R.child ⟨R.parent,S.height,R.width,S.height,S.height,R.parent⟩

theorem cover (fee N : ℕ) (S : Schedule) (Q r : ℕ)
    (hq : Q∈FifthIncoming.fieldPrimes S.height) (hr : r∈FifthIncoming.offsets S.height)
    (rows : List Frame) : Covers fee N S Q r (quote fee N S) rows := by
  intro R _ m qp small
  have qBound : Q≤S.height := (FifthIncoming.fieldPrimeData hq).2.2
  have rBound : r≤S.height := by
    have hl := (Finset.mem_Ioc.mp hr).2
    omega
  letI : NeZero m.prime := ⟨qp.ne'⟩
  have slopeBound : (residue Q r m).val≤R.parent := (ZMod.val_lt _).le.trans small
  have lenP := Nat.size_le_size small
  have lenQ := Nat.size_le_size qBound
  have lenR := Nat.size_le_size rBound
  have lenS := Nat.size_le_size slopeBound
  have lenProduct := Nat.size_le_size (Nat.mul_le_mul qBound small)
  unfold quote localAllowance countAllowance rankAllowance floorUnitPrice width BitPrivateStripDecodePrice.debitLimit
  dsimp only
  gcongr

end BitAuxiliaryQuotation

set_option linter.hashCommand false in
#print axioms BitAuxiliaryQuotation.cover
