module

public import BitTapePackDemandProgram

@[expose] public section

/-! An a priori bound on the count of private rows suffices to price
the demand pass. No advance scan of that count is needed. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 60000

open BitYPrivate (listTree)
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Word)
open Survey (wr state largest)
open BitPublicDemandClock (select)
noncomputable section
namespace Demand
variable {n M k N : ℕ}


theorem walk_mono (p : T) {M W n r : ℕ} (h : M≤W) (l : n≤r) :
    Walk.price p M n ≤ Walk.price p W r := by
  have a : TreeIO.cubic p (600*(M+1)) ≤ TreeIO.cubic p (600*(W+1)) := by
    unfold TreeIO.cubic
    dsimp only
    unfold Arena.segmentCost Boot.price Arena.work Arena.tick Extract.price Arena.price TreeIO.gas
    gcongr
  unfold Walk.price Walk.unit
  gcongr

theorem before_mono (bit : Bool) {M W : ℕ} (h : M≤W) :
    Survey.Before.cost bit M≤Survey.Before.cost bit W := by
  unfold Survey.Before.cost Once.price
  apply Nat.add_le_add_left
  apply walk_mono _ _ le_rfl
  unfold Emits.fee
  gcongr

theorem price_mono (M : ℕ) : Monotone (price M) := by
  intro n r l
  have sm : cap M n ≤ cap M r := by
    have := Nat.size_le_size l
    unfold cap
    omega
  have w : room M n ≤ room M r := by unfold room;omega
  have g := Nat.mul_le_mul_right M l
  have i : (Survey.solver code).fee (Survey.cap (cap M n)) ≤
      (Survey.solver code).fee (Survey.cap (cap M r)) := by
    unfold Emits.fee Survey.cap;gcongr
  have t : Emit.fast.fee (Emit.cap (room M n)) ≤ Emit.fast.fee (Emit.cap (room M r)) := by
    unfold Emits.fee Emit.cap;gcongr
  have p := walk_mono (Survey.solver code).code i l
  have q := walk_mono Emit.fast.code t l
  have a := before_mono false w
  have b := before_mono true w
  have c := Dictionary.mono w g
  unfold price Strip.price
  gcongr

theorem mono : Mono price := price_mono

end Demand
end
end BitTape.Packing
#print axioms BitTape.Packing.Demand.mono
