module

public import ReachedNumericalSlot
public import ReachedNativeFiveScreens
public import ReachedSourceListMeanDraft
public import LatePrivateRowTrace

@[expose] public section

/-! Astra 6.2. A concrete numerical slot, from its five screened
remainders through its stopped factor-list descent and checked row.
The remaining sampling input is the reached local prime descent. -/
noncomputable section
namespace ReachedNativeSourceSlot
open FairStoppedSuffix FairStoppedSuffix.Reader ReachedProductMeanDraft
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open MainPrivateStoppedDriver MainPrivateScreenScan LateAddressedSlots
open PrivateWordProduct (Records)
open PrivateAddressedSlots (BoundedNorm)
open LatePrivatePhysicalSearch (Coins Addresses)
open LatePrivateSourceList (Block)
open scoped Classical
set_option synthInstance.maxSize 8000
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 250000

def verify (N Q r a : ℕ) (fs : SmallPart.Factors) (c : Counts) :
    Outcome N Records → SlotReply N Records
  | .failed => .discarded c
  | .factor d h => .halted (.factor ⟨d,h⟩)
  | .row rows => if PrivateCheckedPhysicalRow.defect N Q r a fs (.row rows)
    then .discarded c else .retained (bumpRow c) rows

def readList {N : ℕ} (Q r : ℕ) (source : ℕ→Reader (Outcome N Word)) :
    ReachedNumericalSlot.SourceReader N := fun a fs c =>
  (ReachedSourceListMeanDraft.execute source fs).bind fun out=>.done (verify N Q r a fs c out)

variable {k u v n Q r raw : ℕ} [Fact (2<u)] [Fact (2<v)]
variable (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ)
local notation "X" => LatePrivateRowTrace.engine k (u*v) n Q r f xs bad

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (book : ArrayBook k X raw)
    (caps : Caps) (i : Fin raw) (a : BoundedNorm (u*v)) (used : Counts)
    (source : ℕ→Reader (Outcome (u*v) Word)) (fit : LateInternalFloorMachine.Fit k (u*v) Q r)
    (boxes : ∀ j : Fin 5, 16≤FifthIncomingNormalization.M (u*v)*NativeLateMainSchedule.sourceWidth k (u*v) j)
    (perPrime : ∀ p : ℕ, ∀ g : Outcome (u*v) Word → ℝ, (source p).mean g =
      avg (fun t : Block k (u*v) Q r (Coins k (u*v) Q r) p =>
        g (LatePrivateFloorSearch.source k (u*v) n Q r f xs bad p t)))
    (pay : SlotReply (u*v) Records → ℝ) :
    (ReachedNumericalSlot.run caps (ReachedNativeFiveScreens.gate rh grh k (u*v))
      (readList Q r source) used a.val.val).mean pay =
      avg (fun t : SlotBook k X => pay (LateNumericPrivateDriver.attemptNat X
        (Function.update book i t) caps i.val used a.val.val)) := by
  apply ReachedNumericalSlot.actual X book caps i a used _ _ (ReachedNativeFiveScreens.gate_mean rh grh k (u*v))
  intro b fs c valid w
  rw [readList,mean_bind]
  change (ReachedSourceListMeanDraft.execute source fs).mean (fun z=>w (verify (u*v) Q r b fs c z)) = _
  rw [ReachedSourceListMeanDraft.physical_mean k (u*v) n Q r f xs bad source fs fit boxes valid perPrime]
  apply congrArg avg
  funext z
  rfl

end ReachedNativeSourceSlot
set_option linter.hashCommand false in
#print axioms ReachedNativeSourceSlot.original
