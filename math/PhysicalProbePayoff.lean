module

public import NativeProbeIdealTable
public import PhysicalOpenedMetadata
public import PhysicalOriginalEpochFloor

@[expose] public section

/-! Astra 6.2. The certified contribution of an actual optional probe table.
Only proved separating returns contribute to this lower bound. No query
to a separation predicate is needed by the sampling algorithm. -/
noncomputable section
namespace PhysicalProbePayoff
open PhysicalOpenedEpoch PhysicalReturnedMain PhysicalReturnedSlots NativeProbeCheckedFamily
open NativeProbeRejectionTable PhysicalNativeSetup NativeMixedLedger PhysicalMarkedContinuation
open OriginalPhysicalSetupSelected (Seeds)
open OriginalAuxiliaryPool OriginalPhysicalSetupPool FifthWindowCase FifthIncoming FifthIncomingPublic
open FieldIncidences (Form)
open AuxiliaryPrintedScales AuxiliaryPrintedProfile NativeProbeIdealTable
open PrivateVirtualUniform Finset
open scoped Classical BigOperators
set_option maxRecDepth 22000
set_option maxHeartbeats 5900000
set_option synthInstance.maxSize 6000

section Local
variable {u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
  (S : Seeds (u*v) n m) (dn : n+2=mainDegree (u*v)) (dm : m+2=ActualFieldDegree.degree d (u*v))
  (a : FieldDraw) (as : List FieldDraw) (su : mainSupport (u*v) n a)
  (sa : ∀x∈as,auxSupport (u*v) m x) {f : Form (n+2)} {fs : List (Form (m+2))}
  (ran : execute (physical (N:=u*v) S.mainBase.form) (physical (N:=u*v) S.auxBase.form) a as=.row (f,fs))
  (reserve : ℚ)
local notation "pp" => PhysicalOpenedEpoch.P S dm a as sa ran
local notation "xx" => PhysicalOpenedEpoch.X S dn a reserve
local notation "adm" => xm S dn a as su ran reserve

def outcome (out : Option (Tuple pp xx adm)) : ℝ :=
  match out with
  | none => 0
  | some table =>
    if good : Good pp xx adm table then
      let rows:=probes pp xx adm table
      let fam:=F S dn dm a as su sa ran reserve rows
      let check:=C S dn dm a as su sa ran reserve rows (drawn pp xx adm table) ((separates pp xx adm table).mp good)
      factorMass fam check.guard check.book check.usable (initializedPool pp).fields
        xx (KalaiOuterAcceptance.scale_covers (u*v))
    else 0

theorem nonnegative (out : Option (Tuple pp xx adm)) :
    0≤outcome S dn dm a as su sa ran reserve out := by
  cases out with
  | none => exact le_refl _
  | some table =>
    simp only [outcome]
    split
    · unfold factorMass
      apply sum_nonneg
      intro book _
      apply mul_nonneg (PrivateAddressedArray.weight_nonneg _ _)
      apply sum_nonneg
      intro z _
      apply mul_nonneg (PublicReachedCoinLaw.weight_nonneg _)
      unfold KalaiPhysicalPrivateRow.physicalEventMass
      apply sum_nonneg
      intro ends _
      split
      · exact MainPrivateJointSign.array_nonneg _ _
      · exact le_refl _
    · exact le_refl _

theorem counts (out : Tuple pp xx adm) :
    PhysicalOpenedMetadata.Counts (F S dn dm a as su sa ran reserve (probes pp xx adm out)) :=
  fun _=>rfl

end Local

def average {α : Type*} [Fintype α] (f : α→ℝ) : ℝ := (∑t,f t)/(Fintype.card α:ℝ)

theorem onReturns {α τ : Type*} [Fintype α] [Nonempty α]
    (draw : α→Option τ) (good : τ→Prop) (value : Option τ→ℝ) (s b : ℝ) (sp : 0≤s)
    (np : ∀t,0≤value (draw t)) (localFloor : ∀t out,draw t=some out → good out → s≤value (some out))
    (loss : prob (fun t=>Bad good (draw t))≤b) :
    s*(1-b)≤average (fun t=>value (draw t)) := by
  have live : (Fintype.card α:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have each (t) : s≤value (draw t)+s*indicator (Bad good (draw t)) := by
    by_cases bad : Bad good (draw t)
    · simpa only [indicator,if_pos bad,mul_one] using (le_add_of_nonneg_left (np t) : s≤value (draw t)+s)
    · obtain ⟨out,returned,usable⟩:=Classical.not_not.mp bad
      rw [indicator,if_neg bad,mul_zero,add_zero,returned]
      exact localFloor t out returned usable
  have total:=avg_mono each
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ live,sum_add_distrib,←mul_sum,add_div,mul_div_assoc] at total
  change s≤average (fun t=>value (draw t))+s*prob (fun t=>Bad good (draw t)) at total
  linarith only [total,mul_le_mul_of_nonneg_left loss sp]
end PhysicalProbePayoff
#print axioms PhysicalProbePayoff.nonnegative
#print axioms PhysicalProbePayoff.onReturns
