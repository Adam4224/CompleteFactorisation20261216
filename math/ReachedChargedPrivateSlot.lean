module

public import ReachedNativeSourceSlot
public import ReachedPrivateMeterDraft

@[expose] public section

/-! Astra 6.2. The native five screens feed their actual factor list to
the stopped, charged recursive search. Its returned records are checked
at the numerical norm. The logical book occurs only in the comparison. -/
noncomputable section
namespace ReachedChargedPrivateSlot
open FairStoppedSuffix FairStoppedSuffix.Reader ReachedProductMeanDraft
open LateAddressedSlots MainPrivateStoppedDriver MainPrivateScreenScan
open PrivateWordProduct (Records)
open scoped Classical
set_option maxRecDepth 22000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8000

def readSource (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N n Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ) (C d : ℕ) :
    ReachedNumericalSlot.SourceReader N := fun a fs c =>
  (ReachedPrivateMeterDraft.execute rh grh k N n Q r f xs bad C d fs).bind
    fun z=>.done (ReachedNativeSourceSlot.verify N Q r a fs c z.2)

private theorem transfer {T : Type*} {a b : Fintype T} (f g : T→ℝ) (h : ∀x,f x=g x) :
    @avg T a f = @avg T b g := by
  cases Subsingleton.elim a b
  exact congrArg avg (funext h)

variable {k u v n Q r : ℕ} [Fact (2<u)] [Fact (2<v)]
variable (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ)
local notation "X" => LatePrivateRowTrace.engine k (u*v) n Q r f xs bad

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fit : LateInternalFloorMachine.Fit k (u*v) Q r)
    (boxes : ∀j : Fin 5,16≤FifthIncomingNormalization.M (u*v)*NativeLateMainSchedule.sourceWidth k (u*v) j)
    (C d : ℕ) (caps : Caps) (used : Counts) (a : ℕ) (pay : SlotReply (u*v) Records → ℝ) :
    (ReachedNumericalSlot.run caps (ReachedNativeFiveScreens.gate rh grh k (u*v))
      (readSource rh grh k (u*v) n Q r f xs bad C d) used a).mean pay =
      avg (fun t : SlotBook k X=>pay (ReachedNumericalSlot.localReply X caps used a t)) := by
  let book : ArrayBook k X 1 := fun _=>Classical.choice (inferInstance : Nonempty (SlotBook k X))
  apply ReachedNumericalSlot.every_norm X book caps 0 a used _ _
    (ReachedNativeFiveScreens.gate_mean rh grh k (u*v))
  intro b fs c positive w
  rw [readSource,mean_bind]
  change (ReachedPrivateMeterDraft.execute rh grh k (u*v) n Q r f xs bad C d fs).mean
    (fun z=>w (ReachedNativeSourceSlot.verify (u*v) Q r b fs c z.2)) = _
  rw [ReachedPrivateMeterDraft.physical_mean rh grh k (u*v) n Q r f xs bad C d fs fit boxes positive
    (fun out=>w (ReachedNativeSourceSlot.verify (u*v) Q r b fs c out))]
  apply transfer
  intro z
  rfl

end ReachedChargedPrivateSlot
set_option linter.hashCommand false in
#print axioms ReachedChargedPrivateSlot.original
