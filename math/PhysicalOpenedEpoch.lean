module

public import PhysicalReturnedMain

@[expose] public section

/-! Astra 6.2. On the actual field-setup return, the fixed-schedule
private epoch needs only the probe output, its size and the stated
recognition constants. Both main and auxiliary supply come from the
single original setup event that is priced before any probe is drawn. -/
noncomputable section
namespace PhysicalOpenedEpoch
open Filter Real PhysicalReturnedMain PhysicalReturnedSlots PhysicalNativeSetup
open NativeInitializedField NativeMixedLedger NativeProbeCheckedFamily
open PhysicalMarkedContinuation PhysicalColumnAllowance FifthIncoming FifthIncomingPublic FifthWindowCase
open MainPrivatePrintedEpochLimit KalaiClassLaw MainTopRecursiveInterface
open AuxiliaryPrintedProfile AuxiliaryPrintedScales OriginalAuxiliaryPool OriginalPhysicalSetupPool
open OriginalPhysicalSetupSelected (Seeds)
open PrivateAddressedSlots MainInternalChildLoop
open FieldIncidences (Form)
open scoped Classical BigOperators Topology
set_option maxRecDepth 23000
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 6000

variable {N k n m : ℕ}
def Drawn (F : Family N k) := ∀(j : FieldSlot k)(i : Fin (F.probeCount j)),
    ∃s∈ProbePopulation.trials (ProbePrintedWindow.xNat (NativeProbeParameters.precision
      (F.proposal j) (NativeMixedPrepared.Family.width (N:=N) j))) (F.level j+2),
    ProbePopulation.proposal (ProbeRootEnumeration.roots (F.proposal j).f) s=some (F.probes j i)
def Separates (F : Family N k) := ∀j,SignedCertificates.Usable (F.proposal j).beta (F.proposal j).f
    (F.proposal j).A (NativeProbeParameters.keep (F.proposal j)) (F.probes j)

section Data
variable [NeZero N] (S : Seeds N n m) (dn : n+2=mainDegree N) (dm : m+2=ActualFieldDegree.degree d N)
  (a : FieldDraw) (as : List FieldDraw) {f : Form (n+2)} {fs : List (Form (m+2))}
  (su : mainSupport N n a) (sa : ∀x∈as,auxSupport N m x)
  (ran : execute (physical (N:=N) S.mainBase.form) (physical (N:=N) S.auxBase.form) a as=.row (f,fs))
  (reserve : ℚ)
abbrev X := context S dn a reserve
abbrev P := poolFrom S dm a as sa ran
abbrev mainRun := (OriginalPhysicalSetupPool.returned _ _ _ _ _ _ ran).1
abbrev xm := PhysicalReturnedMain.admissible S dn a reserve su (mainRun S a as ran)
variable (probe : Probes (initializedPool (P S dm a as sa ran)) (X S dn a reserve) (xm S dn a as su ran reserve))
abbrev F := family (initializedPool (P S dm a as sa ran)) (X S dn a reserve) (xm S dn a as su ran reserve) probe
abbrev C (draw : Drawn (F S dn dm a as su sa ran reserve probe)) (usable : Separates (F S dn dm a as su sa ran reserve probe)) :=
  checked (P S dm a as sa ran) (X S dn a reserve) (xm S dn a as su ran reserve) probe
    (main_return S dn a reserve su (mainRun S a as ran)) (aux_returns S dm a as sa ran)
    (PhysicalReturnedMain.bad S dn a reserve _) draw usable
end Data

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {c : ℝ} (cp : 0<c) (models : FastEllipticPublished.PublishedTriples c)
    (reserve : ℚ) (rp : 0<reserve) (power : ℕ) :
    ∀ᶠ N : ℕ in atTop,Odd N → MainPrivateGenusLimit.Rough N →
    ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],∀ (_eq : u*v=N),u.Coprime (3*v) →
    ∀ (pos : 0<u*v),¬(u*v).Prime → ∀{n m : ℕ} (S : Seeds (u*v) n m) (dn : n+2=mainDegree (u*v))
      (dm : m+2=ActualFieldDegree.degree d (u*v)) (a : FieldDraw) (as : List FieldDraw)
      (su : mainSupport (u*v) n a) (sa : ∀x∈as,auxSupport (u*v) m x)
      {f : Form (n+2)} {fs : List (Form (m+2))}
      (ran : execute (physical (N:=u*v) S.mainBase.form) (physical (N:=u*v) S.auxBase.form) a as=.row (f,fs)),
    ¬PhysicalFieldsSupply.loss S dn pos a as →
    ∀ p : Probes (initializedPool (P S dm a as sa ran)) (X S dn a reserve) (xm S dn a as su ran reserve),
    let Fam:=F S dn dm a as su sa ran reserve p
    metadata Fam≤(u*v).size^power → ∀ (draw : Drawn Fam) (usable : Separates Fam),
    let checked:=C S dn dm a as su sa ran reserve p draw usable
    (1/(MainPrivateGenusLimit.squareMapCard (u*v):ℝ))*(1/4:ℝ) ≤
      factorMass Fam checked.guard checked.book checked.usable (initializedPool (P S dm a as sa ran)).fields
        (X S dn a reserve) (KalaiOuterAcceptance.scale_covers (u*v)) := by
  filter_upwards [PhysicalFiveScreenEpoch.original rh grh lpp cp models reserve rp power] with N epoch
  intro odd rough u v hu hv ne eq cop pos nc n m S dn dm a as su sa f fs ran no p Fam «meta» draw usable book
  subst N
  have loss : ¬(OriginalPhysicalSetupCoverage.missing (u*v) S.auxBase.form as ∨
      PhysicalFieldsSupply.mainLoss S dn pos a) := by simpa only [PhysicalFieldsSupply.loss,ran] using no
  have cover:=PhysicalReturnedSlots.covers S dm a as sa ran (fun h=>loss (Or.inl h))
  have r:=epoch odd rough u v rfl dn cop pos nc S.mainBinary S.mainMonic S.mainIrreducible S.mainDegree
    S.mainBase a.1 su.1 a.2.1 su.2.1 (xm S dn a as su ran reserve).2.2.1 a.2.2 su.2.2.2 su.2.2.1
    (X S dn a reserve).bad _ (KalaiOuterAcceptance.scale_covers (u*v)) (xm S dn a as su ran reserve)
    (initializedPool (P S dm a as sa ran)) p book «meta» ((NativeProbeCheckedFamily.covers _).mpr cover)
    (fun h=>loss (Or.inr h))
  exact r
end PhysicalOpenedEpoch
