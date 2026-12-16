module

public import NativeLateMainMixtureLaw
public import LateInternalTailAtFibre
public import LateInternalAcceptedFloor
public import LateInternalRealizedRare
public import LateInternalGuard
public import LateInternalResidual
public import LateAuxiliaryRates
import all FifthIncomingPublic

@[expose] public section

/-! Astra 6.2. A printed-scale half-tail about the realized mean on
every eligible internal depth and retained setup law. -/
noncomputable section
namespace LateInternalRealizedTail
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open LateInternalGeometry LateInternalProfile
open OriginalMainCalibration (Mode)
open PhysicalPointTest (Request)
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule (width sigma)
open NativeLateMainIncoming (Incoming incomingData)
open NativeLateMainRootTape (originalSampler)
open LateInternalReferenceBudget (scale ceiling Kp)
open LateInternalTailAtFibre (remainder)
open MainRoutedEarlyResidual (closePrice)
open NativeLateMainFibre (original)
open NativeLateMainMixtureLaw (Address Word prospective coefficients selected read)
open FifthIncomingPublic (markedMean BaseFamily)
open PhysicalAcceptedMoments (accept)
open MainPrivateGenusLimit (Rough)
open LateInternalCountError (observed)
open OriginalFieldLaw FiniteExpectation
open private markedScale from FifthIncomingPublic
open scoped Classical BigOperators Topology
set_option maxHeartbeats 15000000
set_option maxRecDepth 28000
set_option linter.hashCommand false
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def observedFailure {q N n : ℕ} [NeZero q] (k : ℕ) (e : ℕ) (o : Request (cut k N e)) (Q r : ℕ)
    (large : 64≤N.size) (f : FieldIncidences.Form (n+2)) (t : ZMod q) (xs : Word) : Prop :=
  let Z := observed k N e o f Q r t
  FiniteRealizedTail.failure (1/2) ((original k N Q r large f t).mean Z) (Z xs)

def retainedFailure {q N n : ℕ} [NeZero q] [NeZero N] (k : ℕ) (e : ℕ) (o : Request (cut k N e)) (Q r : ℕ)
    (large : 64≤N.size) (f : FieldIncidences.Form (n+2)) (t : ZMod q) (xs : Word) : Prop :=
  let Z := observed k N e o f Q r t
  let P := original k N Q r large f t
  FiniteRealizedTail.failure (1/2) ((conditioned P (accept (N:=N) Q r f)).mean Z) (Z xs)

def signedWord {q N n : ℕ} (k : ℕ) (e : ℕ) (o : Request (cut k N e)) (Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (t : ZMod q) (xs : Word) : ℝ :=
  (remainder k N e o f Q r t (PhysicalFiniteSampler.decode (n+2) xs)/(scale k N e q o))^2

def signedPrice : ℝ := 8*(2*LateInternalReferenceBudget.K^2)^2*(54+3*closePrice)
def charge : ℝ := 2*(3+LateInternalTailAtFibre.residualPrice*signedPrice)

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e → ∀[NeZero N],Odd N → Rough N →
      ∀q : Incoming k N,q.val≤(2:ℕ)^e → ∀o : Mode e (cut k N e) ω ω0,
      ∀n,n+2=mainDegree N → ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) B₂) (large : 64≤N.size) (env : 0<envSize (M N)),
    let P := NativeLateMainJointLaw.law k N (M N) (n+2) large env
    let R := PhysicalRootedLaw.mark (q:=q.val) base.form
    let mass := PhysicalRootedLaw.count P R (fun _=>1)
    0<mass ∧ ∀mp : 0<mass,
      let J := PhysicalRootedLaw.rooted P R mp
      let A := fun z : PhysicalRootedLaw.Tape×ZMod q.val=>NativeLateMainJointLaw.accepted (N:=N) base.form z.1
      let K := conditioned J A
      let G₀ := fun z : PhysicalRootedLaw.Tape×ZMod q.val=>
        observedFailure k e o.ask z.1.1.1 z.1.1.2 large (base.form z.1.1.1 z.1.1.2) z.2 z.1.2
      let G₁ := fun z : PhysicalRootedLaw.Tape×ZMod q.val=>
        retainedFailure k e o.ask z.1.1.1 z.1.1.2 large (base.form z.1.1.1 z.1.1.2) z.2 z.1.2
      J.prob G₀≤charge*(D N)^(-7*B N) ∧ K.prob G₁≤charge*(D N)^(-7*B N) := by
  apply LateInternalProfile.uniform (LateInternalProfile.live late)
  intro e₀ fit
  filter_upwards [LateInternalTailAtFibre.selected rh grh late e₀ fit ω ω0,
    LateInternalAcceptedFloor.actual rh grh late e₀ fit ω ω0,
    NativeLateMainAcceptedFloor.small,LateInternalResidual.original late rh grh e₀ fit ω ω0,LateInternalGuard.cutoff,
    LateInternalReferenceBudget.selected rh grh late e₀ fit ω ω0,LateInternalRealizedRare.normalized late rh grh,
    NativeLateMainMark.original late rh,
    LateAuxiliaryRates.expPrice 48 0 (969/1000) (by norm_num) (by norm_num) (by norm_num),geometry,fit]
    with N localTail setup shrunk signed tags scales rareCase marks rarePrice geom good
  intro nz odd rough q qc o n deg B₂ irr mon bd base large env P R mass
  let e := e₀ N
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let f := base.form
  let p := prospective q.val (M N) env
  let C := fun (_ : Address q.val)=>coefficients k N (n+2) large
  let Root := selected (q:=q.val) f
  let J' := OriginalFieldLaw.marked p C Root
  let acceptLabel := fun (a : Address q.val) xs=>accept (N:=N) a.1.1 a.1.2 (f a.1.1 a.1.2) xs
  let A' := fun z : Tape (Address q.val) Word=>acceptLabel z.1 z.2
  let exceptional := fun (a : Address q.val)=>LateInternalRealizedRare.rare k N e q.val a.1.1 a.1.2 a.2
  let countWord := fun Q r (t : ZMod q.val) xs=>observed k N e o.ask (f Q r) Q r t xs
  let Z := read countWord
  let errWord := fun Q r (t : ZMod q.val) xs=>signedWord k (N:=N) e o.ask Q r (f Q r) t xs
  let E := read errWord
  let η := (D N)^(-7*B N)
  let rp := LateInternalTailAtFibre.residualPrice
  let P₀ := fun a=>conditioned (C a) (Root a)
  let μ := fun a=>(P₀ a).mean (fun x=>Z ⟨a,x⟩)
  let ν := fun a=>(conditioned (P₀ a) (acceptLabel a)).mean (fun x=>Z ⟨a,x⟩)
  let A₀ := fun z : Tape (Address q.val) Word=>FiniteRealizedTail.failure (1/2) (μ z.1) (Z z)
  let A₁ := fun z : Tape (Address q.val) Word=>FiniteRealizedTail.failure (1/2) (ν z.1) (Z z)
  let localPrice := 3+rp*signedPrice
  let labelGood := rareCase e good odd rough q qc n deg base large env
  refine ⟨labelGood.1,?_⟩
  intro mp J A K G₀ G₁
  obtain ⟨keep,rareBound,_⟩ := labelGood.2 mp
  have tag : ∀l : ℕ,l.Prime → l≤y N → ¬l∣N :=
    fun l lp ll=>rough l lp (ll.trans tags)
  let markedMass := markedMean (originalSampler k N large) (M N) f (fun _ _ (_ : ZMod q.val) _=>1)
  have mLow : (1:ℝ)/8≤markedMass := (marks n deg q large f).1
  have mr := (by norm_num : (0:ℝ)<1/8).trans_le mLow
  have positive : 0<p.mean (density (q.val:ℝ) C Root) := by
    change 0<(prospective q.val (M N) env).mean
      (density (q.val:ℝ) (fun _=>coefficients k N (n+2) large) (selected f))
    rw [NativeLateMainMixtureLaw.mass large env f]
    exact mr
  have supported (a : Address q.val) (w : 0<density (q.val:ℝ) C Root a) :
      admissible q.val a.1.1 a.1.2 a.2 := by
    by_contra h
    change 0<density (q.val:ℝ) (fun _=>coefficients k N (n+2) large) (selected f) a at w
    rw [NativeLateMainMixtureLaw.likelihood,if_neg h] at w
    exact (lt_irrefl 0) w
  have loc (a : Address q.val) (ha : a∈p.support) (rare : ¬exceptional a) (pos : 0<density (q.val:ℝ) C Root a) :
      (P₀ a).prob (fun x=>FiniteRealizedTail.failure (1/3) (μ a) (Z ⟨a,x⟩))≤
        2*η+rp*(P₀ a).mean (fun x=>E ⟨a,x⟩) := by
    obtain ⟨hQ,hr⟩ := NativeLateMainMixtureLaw.addressSupport ha
    have w := supported a pos
    have qu : IsUnit (a.1.1:ZMod N) := Classical.not_not.mp (fun h=>rare (Or.inl h))
    have many : childReference q.val (y N) (M N) (width k N e)/2≤
        ((childBox q.val (y N) (M N) (width k N e) a.1.1 a.1.2 a.2).card:ℝ) := le_of_not_gt (fun h=>rare (Or.inr h))
    change (P₀ a).prob (fun x=>FiniteRealizedTail.failure (1/3)
      ((P₀ a).mean (countWord a.1.1 a.1.2 a.2)) (countWord a.1.1 a.1.2 a.2 x))≤_
    change _≤2*η+rp*(P₀ a).mean (errWord a.1.1 a.1.2 a.2)
    dsimp only [P₀,C,Root]
    rw [NativeLateMainMixtureLaw.fibre large f w]
    exact localTail n deg q qc o base large a.1.1 a.1.2 hQ hr qu a.2 w many
  have shift (a : Address q.val) (ha : a∈p.support) (rare : ¬exceptional a) (pos : 0<density (q.val:ℝ) C Root a) :
      0≤μ a ∧ |ν a-μ a|≤μ a/9 := by
    obtain ⟨hQ,hr⟩ := NativeLateMainMixtureLaw.addressSupport ha
    have w := supported a pos
    have qu : IsUnit (a.1.1:ZMod N) := Classical.not_not.mp (fun h=>rare (Or.inl h))
    have h := setup odd rough n deg tag q qc o irr mon bd base large a.1.1 a.1.2 hQ hr qu a.2 w
    have eqFibre := NativeLateMainMixtureLaw.fibre (k:=k) large f w
    change P₀ a=NativeLateMainFibre.original k N a.1.1 a.1.2 large (f a.1.1 a.1.2) a.2 at eqFibre
    change 0≤(P₀ a).mean (countWord a.1.1 a.1.2 a.2) ∧
      |(conditioned (P₀ a) (acceptLabel a)).mean (countWord a.1.1 a.1.2 a.2)-
        (P₀ a).mean (countWord a.1.1 a.1.2 a.2)|≤(P₀ a).mean (countWord a.1.1 a.1.2 a.2)/9
    rw [eqFibre]
    exact ⟨h.2.2.1,h.2.2.2.1.trans ((mul_le_mul_of_nonneg_right shrunk.2 h.2.2.1).trans_eq (by ring))⟩
  have η0 : 0≤η := rpow_nonneg (zero_le_one.trans geom.1) _
  have rp0 : 0≤rp := mul_nonneg (by norm_num) (sq_nonneg _)
  have mixture := FiniteRealizedTail.rootedMixture p C Root acceptLabel exceptional Z E
    (Nat.cast_nonneg q.val) (mul_nonneg (by norm_num) η0) rp0 (fun _=>sq_nonneg _) positive loc shift
  have rEq : J.prob (fun z=>LateInternalRealizedRare.rare k N e q.val z.1.1.1 z.1.1.2 z.2)=
      J'.prob (fun z=>exceptional z.1) :=
    NativeLateMainMixtureLaw.sameRaw large env f
      (fun Q r t _=>if LateInternalRealizedRare.rare k N e q.val Q r t then 1 else 0) mp
  have exception : J'.prob (fun z=>exceptional z.1)≤η := by
    rw [←rEq]
    have spend : 48*exp (-(969/1000:ℝ)*H N)≤η := by
      simpa only [rpow_zero,mul_one] using rarePrice
    exact rareBound.trans spend
  let c := scale k N e q.val o.ask
  let b := ceiling k N e q.val o.ask
  let m := childReference q.val (y N) (M N) (width k N e)
  let k₂ := 2*LateInternalReferenceBudget.K^2
  let cost := 54+3*closePrice
  have cost0 : 0≤cost := by norm_num [cost,closePrice]
  have hw := scales q.val o (incomingData q).1 (incomingData q).2.1.le qc
  have cp : 0<c := hw.2.1
  have scaleB : m*b≤k₂*c := hw.2.2.2.1
  have mb0 : 0≤m*b := (exp_pos _).le.trans hw.2.2.1
  let T := fun Q r (t : ZMod q.val) xs=>remainder k N e o.ask (f Q r) Q r t (PhysicalFiniteSampler.decode (n+2) xs)
  have raw : markedMean (originalSampler k N large) (M N) f (fun Q r t xs=>(T Q r t xs)^2)≤
      cost*η*(m*b)^2 := signed n deg q qc o tag irr mon bd base large
  have square := raw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mb0 scaleB 2) (mul_nonneg cost0 η0))
  have sEq : markedMean (originalSampler k N large) (M N) f errWord=
      (1/c^2)*markedMean (originalSampler k N large) (M N) f (fun Q r t xs=>(T Q r t xs)^2) := by
    have e : errWord=fun Q r t xs=>(1/c^2)*(T Q r t xs)^2 := by
      funext Q r t xs
      change (T Q r t xs/c)^2=_
      rw [div_pow,one_div,div_eq_mul_inv]
      exact mul_comm _ _
    rw [e,markedScale]
  have signedEnergy : J'.mean E≤signedPrice*η := by
    change J'.mean (read errWord)≤_
    rw [NativeLateMainMixtureLaw.original large env f errWord positive,sEq]
    apply (div_le_iff₀ mr).mpr
    have z := mul_le_mul_of_nonneg_left square (div_nonneg zero_le_one (sq_nonneg c))
    have eq : (1/c^2)*(cost*η*(k₂*c)^2)=cost*η*k₂^2 := by
      field_simp [cp.ne'] <;> ring
    rw [eq] at z
    have C0 : 0≤signedPrice := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) cost0
    have p := mul_le_mul_of_nonneg_left mLow (mul_nonneg C0 η0)
    have factor : cost*η*k₂^2=(signedPrice*η)*(1/8) := by unfold signedPrice;dsimp only [cost,k₂];ring
    rw [factor] at z
    exact z.trans p
  have target : J'.prob (fun z=>exceptional z.1)+2*η+rp*J'.mean E≤localPrice*η := by
    dsimp only [localPrice]
    linarith only [exception,mul_le_mul_of_nonneg_left signedEnergy rp0]
  have eqRaw : J.prob G₀=J'.prob A₀ := by
    let F := fun Q r (t : ZMod q.val) xs=>if observedFailure k e o.ask Q r large (f Q r) t xs then (1:ℝ) else 0
    have h := NativeLateMainMixtureLaw.sameRaw large env f F mp
    refine h.trans (J'.congr ?_)
    intro z hz
    have ad := NativeLateMainMixtureLaw.admissibleSupport large env f positive hz
    have eqFibre := NativeLateMainMixtureLaw.fibre (k:=k) large f ad
    change (if observedFailure k e o.ask z.1.1.1 z.1.1.2 large (f z.1.1.1 z.1.1.2) z.1.2 z.2 then (1:ℝ) else 0)=_
    have id : observedFailure k e o.ask z.1.1.1 z.1.1.2 large (f z.1.1.1 z.1.1.2) z.1.2 z.2=A₀ z := by
      dsimp only [observedFailure,A₀,μ,Z,NativeLateMainMixtureLaw.read,countWord,P₀,C,Root]
      rw [eqFibre]
    rw [id]
  have positiveA : 0<J.prob A := (by norm_num : (0:ℝ)<1/2).trans_le keep
  have eqSetup : J.prob A=J'.prob A' :=
    (NativeLateMainMixtureLaw.sameAccepted large env f errWord acceptLabel mp).1
  have eqKept : K.prob G₁=(conditioned J' A').prob A₁ := by
    let F := fun Q r (t : ZMod q.val) xs=>if retainedFailure k e o.ask Q r large (f Q r) t xs then (1:ℝ) else 0
    have h := (NativeLateMainMixtureLaw.sameAccepted large env f F acceptLabel mp).2 positiveA
    refine h.trans ((conditioned J' A').congr ?_)
    intro z hz
    have ad := NativeLateMainMixtureLaw.admissibleSupport large env f positive
      (NativeLateMainMixtureLaw.acceptedSupport A' hz)
    have eqFibre := NativeLateMainMixtureLaw.fibre (k:=k) large f ad
    change (if retainedFailure k e o.ask z.1.1.1 z.1.1.2 large (f z.1.1.1 z.1.1.2) z.1.2 z.2 then (1:ℝ) else 0)=_
    have id : retainedFailure k e o.ask z.1.1.1 z.1.1.2 large (f z.1.1.1 z.1.1.2) z.1.2 z.2=A₁ z := by
      dsimp only [retainedFailure,A₁,ν,Z,NativeLateMainMixtureLaw.read,countWord,P₀,C,Root,acceptLabel]
      rw [eqFibre]
    rw [id]
  have raw : J.prob G₀≤localPrice*η := eqRaw.le.trans (mixture.1.trans target)
  have kept : J.prob A*K.prob G₁≤localPrice*η := by
    rw [eqSetup,eqKept]
    exact mixture.2.trans target
  have K0 : 0≤K.prob G₁ := K.mean_nonneg (fun _ _=>by split <;> norm_num)
  have Ahalf := mul_le_mul_of_nonneg_right keep K0
  have t0 : 0≤localPrice*η := mul_nonneg (add_nonneg (by norm_num)
    (mul_nonneg rp0 (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) cost0))) η0
  change J.prob G₀≤(2*localPrice)*η ∧ K.prob G₁≤(2*localPrice)*η
  constructor
  · exact raw.trans ((le_mul_of_one_le_left t0 (by norm_num : (1:ℝ)≤2)).trans_eq (by ring))
  · linarith only [kept,Ahalf]

end LateInternalRealizedTail
set_option linter.hashCommand false in
#print axioms LateInternalRealizedTail.original
