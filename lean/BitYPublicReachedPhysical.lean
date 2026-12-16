module

public import BitYPublicReachedGo
public import BitYFlagTrialRate
import all BitPublicPivotCursor

@[expose] public section

/-! The physical public reader and its source-to-clock reduction when the
trial bound assumes the actual recursive continuation. -/
namespace BitYFlagPublic
open BitXCode BitYCost
open BitYFlag (RData RPublic RFamily PricedProbe AuxCalls)
open BitYPublic (RRows)
open BitYPublic.Fields (RDraw RBads RForms)
open BitYProbeCount (access RNumbers lambdas)
open BitYFamily (I Q Lookups)
open BitYSparseCode (push idx)
open BitXCode (index)
open NativeMixedLedger (FieldSlot)
open LateOpenedProbePayoff (Data)
open RoughReachedSetupData (ProbeNumbers numbers)
open LateUniformProbeFamily (width)
open BitPublicPivotCursor (draws auxSlot)
open BitPublicPivotDebit (SourceForm)
open BitPublicSparseReserve (markWidthWith)
open NativePhysicalPrepared (Returned)
open ReachedPublicCursor (Public)
open BitXUncut (readPublic)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 31000
noncomputable section
variable {k N n m K L : ℕ} [NeZero N] {D : Data k N n m} {out : D.Probes}
  {a : FieldSlot N.size→ProbeNumbers} {known : ∀ i,a i=numbers (D.P i) (width N)}
  {log : Returned (LatePrivateCutoffs.raw k N)} {forms : SourceForm D}
  {d u b g x ρ go : T} {bits : List Bool}

open BitYPublic
open BitAuxiliaryNumberSchedule (mount)
open BitPublicResidentField (family)
open BitPublicSparseReserve (pack)
open BitPublicPaidTerminal (numericalRows)
variable {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {run : T}
  {J W own depth M : ℕ}


theorem counted_reached (hd : RData k N n m D d) (aux : AuxCalls D d (access N.size+500))
    (hb : Lookups (fun _=>RNumbers) L a b) (valid : BitYFlagMark.Valid a b K)
    (hf : RFamily N N.size (family D out a known) (BitYFlag.bundle n m d u b))
    (ok : BitYFlag.Ready (family D out a known) (BitYFlag.bundle n m d u b) J)
    (hx : RRows (LatePrivateCutoffs.raw k N) log x)
    (hg : Forms forms g M)
    (ready : Go.ReachedTrials run k N m rh grh (draws D) forms g (fun i=>(a (auxSlot D i)).bad) M own)
    (width : Mounted.Width (mount k N) W) (le : (mount k N).tail.length ≤ depth)
    (bits : List Bool) (ρ : T) :
    ∃ y, Within (body (Go.code run)) (env (Go.code run) k N n m d u b g x bits ρ) y
      (total D out a known rh grh forms log bits L K W own depth M J) ∧
      BitYFlag.Response N N.size (readPublic D out rh grh a known forms log bits) y := by
  obtain ⟨w,z,start,rw,rz,ez⟩ := assembled hd aux hb valid (Go.code run) u g x bits ρ
  let j := markWidthWith k N n m a
  let e := scope (Go.code run) k N n m d u b g x bits ρ w z j
  have arg : Within .arg e (.pair (.pair w z) (payload n m d u b x j)) 2 := .arg
  have solve := charged hf ok hx (result D rh grh a forms log bits)
  obtain ⟨y,step,r⟩ := Go.counted_reached (A:=Answer) (R:=RA N) (bits:=bits) ready width le rw hg ez hx solve
    (idx 14 (num k) (env:=e) rfl) (idx 13 (num N) (env:=e) rfl) (idx 11 (num m) (env:=e) rfl)
    .literal .literal arg.left.left (idx 3 g (env:=e) rfl) arg.left.right
    (idx 2 x (env:=e) rfl) arg.right (idx 1 (.bits bits) (env:=e) rfl)
  rw [read_eq]
  exact ⟨y,(Within.app .lam start step).mono (by unfold total; omega),r⟩


end
end BitYFlagPublic

namespace BitYFlagPhysical
open BitXCode BitYCost
open BitYFeasible (Small)
open BitYProbeCount (access RNumbers)
open BitYFamily (Lookups)
open BitYFlag (headCost Fits)
open BitYSetup.Field (formBits)
open BitYSetup.Field.Guard (read)
open BitYSeed (natural mainScaleCost auxScaleCost mainSize auxSize)
open BitSeedSelection.IntegerSchedule (mainHeight auxiliaryHeight mainHeight_eq auxiliaryHeight_eq)
open BitNumericalSetupCursor (mainScale auxScale mainScale_eq auxScale_eq)
open BitYBackend (Rate Cost)
open BitYFlagPublic (Visit)
open Filter
open NativeMixedLedger (FieldSlot)
open LateOpenedProbePayoff (Data)
open RoughReachedSetupData (ProbeNumbers numbers numbers_exact)
open LateUniformProbeFamily (width)
open LateOpenedFamilyBudget (levels)
open FifthIncoming (fieldPrimes offsets)
open FiniteGaussianCost (radius)
open FifthWindowCase (mainDegree)
open LateAuxiliarySchedule (fieldDegree)
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 28000
noncomputable section
variable {k N n m : ℕ} {X : ℕ→Type}

open BitYFlag (RData PricedProbe AuxCalls)
open BitYFlagPublic (env body)
open BitYPublic
open BitPublicPivotCursor (draws auxSlot)
open BitYBaseCalls (Coefficients)
open LateAuxiliarySchedule (base charge)
open BitXUncut (readPublic)


def CanRunReached (v : Visit k N) :=
  letI := v.nz
  ∀ {run d u b g x : T} {own : ℕ},
    RData k N v.n v.m v.D d →
    Coefficients N v.n d.left → Coefficients N v.m d.right.left →
    AuxCalls v.D d (access N.size+500) →
    Lookups (PricedProbe v.D.P) (access N.size+15) v.out u →
    Lookups (fun _=>RNumbers) (metadata N v.n v.m) v.a b →
    BitYPublic.Forms v.forms g (auxPrice N v.n v.m) →
    Go.ReachedTrials run k N v.m v.rh v.grh (draws v.D) v.forms g
      (fun i=>(v.a (auxSlot v.D i)).bad) (auxPrice N v.n v.m) own →
    BitYPublic.RRows (LatePrivateCutoffs.raw k N) v.log x →
    ∀ ρ,∃ y, Within (body (Go.code run)) (env (Go.code run) k N v.n v.m d u b g x v.bits ρ) y
      (chargeFor v own) ∧
      BitYFlag.Response N N.size (readPublic v.D v.out v.rh v.grh v.a v.known v.forms v.log v.bits) y

theorem execute_reached (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ v : Visit k N,CanRunReached v := by
  filter_upwards [enough late,valid late,Go.width_ok late] with N lim vals w
  intro v
  let _ := v.nz
  intro run d u b g x own hd hc he aux hp hb hg trials_reached hx ρ
  obtain ⟨fit,le,time⟩ := lim _ _ v.dn v.dm v.D
  have r := BitYFlag.ready_bundle hd hc he aux v.known hp hb fit le time
  have probes : Arrow (BitYFamily.I N.size) (BitYFamily.Q v.D.P) v.out u := by
    intro i z hz
    obtain ⟨y,a,h⟩ := hp.value i z hz
    exact ⟨y,a,h.value⟩
  have fam := BitYFlag.bundle_exact v.known hd probes hb.value
  exact BitYFlagPublic.counted_reached hd aux hb (vals _ _ v.dn v.dm v.D v.a v.known hb)
    fam r hx hg trials_reached w (Go.depth k N) v.bits ρ


end
end BitYFlagPhysical

namespace BitYFlagTrial
open BitXCode BitYCost BitYPublic
open BitYPublic.Mounted (Child ChildCalls Context once one input TrialRule Ready RMode)
open BitYFlagPublic (Visit)
open BitAuxiliaryNumberSchedule (Schedule Frame mount)
open BitAuxiliaryPaidDrive (billedCandidate)
open BitAuxiliaryPaidTrial (trial trial_bound)
open BitAuxiliaryQuotation (cover quote)
open BitPublicPivotCursor (draws auxSlot)
open private actualSupport from BitPublicPivotCursor
open BitYPivot (top top_rate levels le_high)
open FifthIncoming (fieldPrimes offsets)
open AuxiliaryExecutedFrame (Mode)
open BitYBackend (Rate Cost)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
noncomputable section
variable {k N K own : ℕ} {run g : T} {X : ℕ→Type}

open BitYFlagPhysical (auxPrice chargeFor)
open LateAuxiliarySchedule (base charge)


def ReachedVisits (run : T) (C : Context) (own : ℕ) :=
  ∀ R ∈ C.S.first :: C.S.tail, ∀ t, RFrame R t →
    ∀ (m : Mode), 0 < m.prime → m.prime ≤ R.parent → ∀ u, RMode m u →
    ∀ (child : Child C.N) g K, ChildCalls True child g K → Mounted.Present C R child → ∀ bits ρ,
    ∃ f, Within (one run) (.pair (input C t u g bits) ρ) f own ∧
      ∀ xs,∃ y, Call f (.bits xs) y
        (own + billedCandidate (once C R m child xs).2*((C.N.size+1)*K))


theorem complete_reached (htrial : ∀ ρ, Realizes TrialRule trial run ρ)
    (C : Context) (same : C.S=mount k C.N)
    (hq : C.Q∈fieldPrimes C.S.height) (hr : C.r∈offsets C.S.height)
    (h : ReachedVisits run C own) :
    Mounted.Reached True run C (own+top k C.N C.fee) := by
  intro R member t rt m pos le u ru child g K hc present bits ρ
  obtain ⟨f,c,w⟩ := h R member t rt m pos le u ru child g K hc present bits ρ
  obtain ⟨f',_,c',w',_⟩ := Mounted.ready_correct htrial C R member t rt m pos le u ru
    child g K (forget hc) bits ρ
  obtain rfl := BitYProbeCount.evaluation_unique c.value c'.value
  refine ⟨_,_,c,?_,fun _=>Nat.le_add_right _ _⟩
  intro xs
  obtain ⟨y,b⟩ := w xs
  obtain ⟨y',_,b',r,_⟩ := w' xs
  obtain rfl := BitYFlag.apply_unique b.value b'.value
  refine ⟨_,_,b,r,fun _=>⟨Nat.add_le_add_right (Nat.le_add_right _ _) _,?_⟩⟩
  have paid := trial_bound C.rh C.grh C.fee C.N C.S.height R.width C.S.base R.child K
    m C.Q C.r C.F C.bad child xs (child_bound hc) pos hq hr
  have bound := cover C.fee C.N C.S C.Q C.r hq hr _ R member m pos le
  have lim : quote C.fee C.N C.S R ≤ top k C.N C.fee := by
    rw [same] at member ⊢
    exact le_high _ _ (List.mem_map.mpr ⟨R,member,rfl⟩)
  exact paid.trans (Nat.add_le_add_right ((bound.trans lim).trans (Nat.le_add_left _ _)) _)


def ReachedRequired (run : T) (v : Visit k N) (F : T) (own : ℕ) :=
  letI := v.nz
  let xs := draws v.D
  let M := auxPrice N v.n v.m
  ∀ t (ht : RSchedule (mount k N) t) (i : Fin xs.length) a j,
    Call F (num i.val) a j → j≤M → ∀ ha : Fields.RField (v.m+2) (v.forms i) a,
    (∀ l : Fin (v.m+2+1), Call a (num l.val) (integer (v.forms i l)) M) →
    ReachedVisits run ⟨v.rh,v.grh,0,0,N,mount k N,(xs.get i).1,(xs.get i).2.1,
      v.m+2,v.forms i,(v.a (auxSlot v.D i)).bad,t,a,ht,ha⟩ own

theorem trials_reached (htrial : ∀ ρ, Realizes TrialRule trial run ρ) (v : Visit k N) {F : T}
    (h : ReachedRequired run v F own) :
    let _ := v.nz
    Go.ReachedTrials run k N v.m v.rh v.grh (draws v.D) v.forms F
      (fun i=>(v.a (auxSlot v.D i)).bad) (auxPrice N v.n v.m) (own+top k N 0) := by
  intro inst t ht i a j c le ha p
  have support : ((draws v.D).get i).1∈fieldPrimes (mount k N).height ∧
      ((draws v.D).get i).2.1∈offsets (mount k N).height := by
    rw [BitAuxiliaryNumberSchedule.mount_value (NeZero.pos N)]
    exact actualSupport v.D i
  have e := h t ht i a j c le ha p
  exact complete_reached (k:=k) htrial _ (by rfl) support.1 support.2 e


end
end BitYFlagTrial
#print axioms BitYFlagPhysical.execute_reached
#print axioms BitYFlagTrial.trials_reached
