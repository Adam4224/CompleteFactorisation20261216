module

public import BalancedPrimeSquareFinish

@[expose] public section

/-! Astra 6.2. The original bounded-probe experiment for the concrete
family, scoring the complete prime factors actually output. -/
noncomputable section
namespace BalancedPrimeSquareFullEpoch
open BalancedPrimeSquare BalancedPrimeSquareFinish PhysicalMarkedContinuation
open PhysicalOpenedEpoch PhysicalProbePayoff PhysicalProbeSourceLaw PhysicalOriginalFactorMass
open PhysicalReturnedMain PhysicalReturnedSlots NativeProbeCheckedFamily PhysicalNativeSetup
open OriginalPhysicalSetupSelected (Seeds)
open OriginalAuxiliaryPool OriginalPhysicalSetupPool FifthWindowCase FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales AuxiliaryPrintedProfile MainPrivateGenusLimit ActualFieldDegree
open NativeProbeIdealTable PrivateVirtualUniform Finset
open FieldIncidences (Form)
open NativeMixedLedger PrivateAddressedSlots Real Filter
open scoped Classical BigOperators Topology

open NativeMixedLedger NativeMixedPrepared PhysicalNativeGate PhysicalColumnAllowance
open MainPrivateStoppedDriver MainPrivateEpochProbability MainPrivatePostQuota MainPrivateObservedLedger
open MainPrivateJointSign MainPrivateEpochSuccess MainPrivateScreenScan
open KalaiCompositeRow KalaiCompositeHalving KalaiAdaptiveTranscript KalaiClassLaw
open PhysicalPivotPool PhysicalPublicContinuation PrivateAddressedSlots PrivateAddressedArray
open KalaiPhysicalPrivateRow KalaiCompositeAmbient Finset
open scoped Classical BigOperators
set_option maxHeartbeats 5800000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 4096


section Mass
variable {p q k : ℕ} [Fact (2<p)] [Fact (2<q^2)] [NeZero (p*q^2)]
variable (F : Family (p*q^2) k) (G : NativeMixedPrepared.Family.Guards F)
    (T : NativeMixedPrepared.Family.ProbeBook F) (use : PhysicalNativeGate.Usable F)
    (fields : List (Fin k)) (X : Context (p*q^2))

def completeMass {b : ℕ} (bound : KalaiClassLaw.cap (p*(q^2))≤2^b) :=
  ∑ a : ArrayBook X (printedRaw (p*(q^2))), physicalWeight X a *
    (∑ z : Toss F G T use fields X a,PublicReachedCoinLaw.weight z *
      physicalEventMass bound (fun t : Fin (printedRaw (p*(q^2))+1)→Classes p (q^2) =>
        (result (p*q^2) (MainPrivatePostQuota.execute (post F G T use fields X a z) (printedCaps (p*(q^2)) (pages F))
          (tapes X a) (t 0) (fun i=>t i.succ))=some (p,q))))
theorem sameMass (h : Input p q) {b : ℕ} (bound : KalaiClassLaw.cap (p*q^2)≤2^b) :
    completeMass F G T use fields X bound=factorMass F G T use fields X bound := by
  unfold completeMass factorMass
  simp_rw [everyReturn h]
end Mass

section Fields

variable {p q n m : ℕ} [Fact (2<p)] [Fact (2<(q^2))] [NeZero (p*(q^2))]
  (S : Seeds (p*(q^2)) n m) (dn : n+2=mainDegree (p*(q^2))) (dm : m+2=ActualFieldDegree.degree d (p*(q^2)))
  (a : FieldDraw) (as : List FieldDraw) (su : mainSupport (p*(q^2)) n a)
  (sa : ∀x∈as,auxSupport (p*(q^2)) m x) {f : Form (n+2)} {fs : List (Form (m+2))}
  (ran : execute (physical (N:=p*(q^2)) S.mainBase.form) (physical (N:=p*(q^2)) S.auxBase.form) a as=.row (f,fs))
  (reserve : ℚ)
local notation "pp" => PhysicalOpenedEpoch.P S dm a as sa ran
local notation "xx" => PhysicalOpenedEpoch.X S dn a reserve
local notation "adm" => xm S dn a as su ran reserve

def completeOutcome (out : Option (Tuple pp xx adm)) : ℝ :=
  match out with
  | none => 0
  | some table =>
    if good : Good pp xx adm table then
      let rows:=probes pp xx adm table
      let fam:=F S dn dm a as su sa ran reserve rows
      let check:=C S dn dm a as su sa ran reserve rows (drawn pp xx adm table) ((separates pp xx adm table).mp good)
      completeMass fam check.guard check.book check.usable (initializedPool pp).fields
        xx (KalaiOuterAcceptance.scale_covers (p*(q^2)))
    else 0


theorem sameOutcome (h : Input p q) (out : Option (Tuple pp xx adm)) :
    completeOutcome S dn dm a as su sa ran reserve out=outcome S dn dm a as su sa ran reserve out := by
  cases out with
  | none => rfl
  | some table =>
    simp only [completeOutcome,outcome]
    split
    · exact sameMass _ _ _ _ _ _ h _
    · rfl
end Fields

section Pay

variable {p q n m : ℕ} [Fact (2<p)] [Fact (2<(q^2))] [NeZero (p*(q^2))]
  (S : Seeds (p*(q^2)) n m) (dn : n+2=mainDegree (p*(q^2))) (dm : m+2=degree d (p*(q^2)))
  (reserve : ℚ) (draw : ProbeSampler) (a : FieldDraw) (as : List FieldDraw)

def fullPay : ℝ :=
  match ran : execute (physical (N:=p*(q^2)) S.mainBase.form) (physical (N:=p*(q^2)) S.auxBase.form) a as with
  | .factor z _ => if finish (p*q^2) z=(p,q) then 1 else 0
  | .failed => 0
  | .row (_f,_fs) =>
    if su : mainSupport (p*(q^2)) n a then
      if sa : ∀x∈as,auxSupport (p*(q^2)) m x then
        let pool:=PhysicalOpenedEpoch.P S dm a as sa ran
        let xx:=PhysicalOpenedEpoch.X S dn a reserve
        let xm:=PhysicalOpenedEpoch.xm S dn a as su ran reserve
        let exp:=draw pool xx xm
        average (fun t : exp.tape=>completeOutcome S dn dm a as su sa ran reserve (exp.run t))
      else 0
    else 0

theorem samePay (h : Input p q) :
    fullPay S dn dm reserve draw a as=pay S dn dm reserve draw a as := by
  unfold fullPay pay
  split
  next z ok eq =>
    rw [if_pos (complete h ok)]
    split <;> rename_i e <;> first | rfl | cases eq.symm.trans e
  next eq =>
    split <;> rename_i e <;> first | rfl | cases eq.symm.trans e
  next f fs eq =>
    by_cases su : mainSupport (p*q^2) n a
    · by_cases sa : ∀x∈as,auxSupport (p*q^2) m x
      · simp only [dif_pos su,dif_pos sa]
        split
        next z ok e => cases eq.symm.trans e
        next e => cases eq.symm.trans e
        next g gs e =>
          have v:=MainInternalChildLoop.Outcome.row.inj (eq.symm.trans e)
          have pair:=Prod.mk.inj v
          obtain ⟨rfl,rfl⟩:=pair
          apply congrArg average
          funext t
          exact sameOutcome _ _ _ _ _ _ _ _ _ h _
      · simp only [dif_pos su,dif_neg sa]
        split <;> rename_i e <;> first | rfl | cases eq.symm.trans e
    · simp only [dif_neg su]
      split <;> rename_i e <;> first | rfl | cases eq.symm.trans e
end Pay
theorem completeProbability (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {ct : ℝ} (tp : 0<ct)
    (lenstra : FastEllipticTargetOnly.TargetTriples ct) {c : ℝ} (cpos : 0<c) (source : Sources c)
    (reserve : ℚ) (rp : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀p q,p*q^2=N → ∀h : Input p q,
    letI : Fact (2<p) := ⟨BalancedPrimeSquareEpoch.ppos h⟩
    letI : Fact (2<q^2) := ⟨BalancedPrimeSquareEpoch.qpos h⟩
    letI : NeZero (p*q^2) := ⟨(BalancedPrimeSquareEpoch.pos h).ne'⟩
    ∀(n m : ℕ)(S : Seeds (p*q^2) n m)(dn : n+2=mainDegree (p*q^2)) (dm : m+2=degree d (p*q^2))
      (large : 64≤(p*q^2).size) (sp : 0<ShortScorePhysicalWidth.sigma (p*q^2)),
    (1/960:ℝ)≤PhysicalOriginalEpochLaw.J (n:=n) (m:=m) large sp (fullPay S dn dm reserve PhysicalBoundedProbeEpoch.sampler) := by
  filter_upwards [PhysicalBoundedProbeEpoch.balanced rh grh lpp tp lenstra cpos source reserve rp] with N prev
  intro p q eq h n m S dn dm large sp
  letI : Fact (2<p) := ⟨BalancedPrimeSquareEpoch.ppos h⟩
  letI : Fact (2<q^2) := ⟨BalancedPrimeSquareEpoch.qpos h⟩
  letI : NeZero (p*q^2) := ⟨(BalancedPrimeSquareEpoch.pos h).ne'⟩
  have same : fullPay S dn dm reserve PhysicalBoundedProbeEpoch.sampler=
      pay S dn dm reserve PhysicalBoundedProbeEpoch.sampler :=
    funext (fun a=>funext (fun as=>samePay _ _ _ _ _ a as h))
  rw [same]
  exact prev p q eq h n m S dn dm large sp
end BalancedPrimeSquareFullEpoch
#print axioms BalancedPrimeSquareFullEpoch.completeProbability
