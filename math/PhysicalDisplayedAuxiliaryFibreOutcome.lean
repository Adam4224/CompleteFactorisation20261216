module

public import DisplayedAuxiliaryLawBridge
public import PhysicalDisplayedAuxiliaryGuarded

@[expose] public section

/-! Astra 6.2. All displayed auxiliary realized moments and inclusive
half-tails on the physical marked and returned field tables. -/
noncomputable section
namespace PhysicalDisplayedAuxiliaryFibreOutcome
open Filter Real Finset FiniteExpectation OriginalFieldLaw FifthIncoming
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliarySignedScales AuxiliaryOriginalMoment AuxiliaryDividedAnchors AuxiliaryTwentyReferences
open OriginalMainCalibration
open NativeAuxiliaryAcceptedCount NativeAuxiliaryAcceptedMeasure NativeAuxiliaryAcceptedTransfer
open NativeAuxiliarySamplerLaw AuxiliaryTaggedEnergy PhysicalFiniteSampler
open AuxiliaryPrintedNativeMoments (weight)
open SamplingPrimeAcceptedAux (Setup)
open PrintedAuxiliaryPrimeLaw (data)
open LateAuxiliaryPhysicalLaw (raw mark setup place)
open PhysicalPointTest (Request)
open IntegerInputScales
open scoped Classical Topology BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 23000

variable {N : ℕ}

def cellCount (S : Setup N) (p : ℕ) (o : Request (exponent S.row N))
    (z : Address S.q) (xs : Word) : ℝ :=
  PhysicalPrintedAuxiliaryCount.count S p o ⟨⟨(z.1,z.2.1),xs⟩,z.2.2⟩

theorem cellCountExact [NeZero N] (S : Setup N) (p : ℕ) (o : Request (exponent S.row N))
    (mp : 0<PhysicalRootedLaw.count (raw (data S)) (mark (data S)) (fun _=>1)) (z : Address S.q) :
    cellCount S p o z=DisplayedAuxiliaryGuarded.count (N:=N) (DisplayedAuxiliaryLawBridge.machineAt S p o mp) z := by
  funext xs
  have eq := DisplayedAuxiliaryLawBridge.countExact S p o mp ⟨⟨(z.1,z.2.1),xs⟩,z.2.2⟩
  let E:=DisplayedAuxiliaryLawBridge.machineAt S p o mp
  change PhysicalPrintedAuxiliaryCount.count S p o ⟨⟨(z.1,z.2.1),xs⟩,z.2.2⟩=
    (if IsUnit (z.1:ZMod N) then E.Z z xs else 0) at eq
  unfold cellCount DisplayedAuxiliaryGuarded.count
  by_cases u : IsUnit (z.1:ZMod N)
  · simpa only [if_pos u] using eq
  · simpa only [if_neg u] using eq

def realizedRatio (S : Setup N) (p : ℕ) (o : Request (exponent S.row N))
    (P : Address S.q→Law Word) (z : PhysicalRootedLaw.Tape×ZMod S.q) : ℝ :=
  let a:=(place (data S) z).1
  |LateAuxiliaryDeficientRatio.second (P a) (cellCount S p o a)-1|

def realizedFailure (S : Setup N) (p : ℕ) (o : Request (exponent S.row N))
    (P : Address S.q→Law Word) (z : PhysicalRootedLaw.Tape×ZMod S.q) : Prop :=
  let a:=(place (data S) z).1
  PhysicalDisplayedAuxiliaryHalf.failure (P a) (cellCount S p o a) z.1.2

def Result (N : ℕ) (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) : Prop :=
    ∀[NeZero N],∀S : Setup N,
    (S.q=1 ∨ alphabet mainD a N≤S.q) →
    ∀(p : ℕ),0<p → p.Coprime S.q → requests S.row N S.q p →
    S.binary.Monic → Irreducible S.binary → S.binary.natDegree=S.n+2 →
    ∀o : Mode (parentExp S.row N) (exponent S.row N) ω ω0,
    let T:=data S
    1/4≤PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1) ∧
    ∀mp : 0<PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1),
    let J:=PhysicalRootedLaw.rooted (raw T) (mark T) mp
    let K:=conditioned J (fun z=>setup T z.1)
    let E:=DisplayedAuxiliaryLawBridge.machineAt S p o.ask mp
    (1:ℝ)/2≤J.prob (fun z=>setup T z.1) ∧ 0<S.proposal.prob S.accepts ∧
      J.mean (realizedRatio S p o.ask E.localLaw)≤ε ∧ K.mean (realizedRatio S p o.ask (onFibre E))≤ε ∧
      J.prob (realizedFailure S p o.ask E.localLaw)≤(D N)^(-3*B N) ∧
      K.prob (realizedFailure S p o.ask (onFibre E))≤(D N)^(-3*B N)

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,Result N ω ω0 ε := by
  let rows:=table.toFinset
  have caps : ∀ᶠ N : ℕ in atTop,∀R∈table,
      ∀q p,0<q → 0<p → requests R N q p → p≤alphabet mainD 2048 N := by
    have each : ∀R : rows,∀ᶠ N : ℕ in atTop,
        ∀q p,0<q → 0<p → requests R.val N q p → p≤alphabet mainD 2048 N:=
      fun R=>(requestCaps (List.mem_toFinset.mp R.property)).mono
        (fun _ h q p qp pp req=>(h q p qp pp req).2.2)
    filter_upwards [eventually_all.mpr each] with N all
    intro R hR
    exact all ⟨R,List.mem_toFinset.mpr hR⟩
  filter_upwards [PhysicalDisplayedAuxiliaryGuarded.simultaneous rh grh ω ω0 ε ep,
    PhysicalPrintedAuxiliaryCount.capRough,PhysicalPrintedAuxiliaryCount.massBounds rh,caps]
    with N printed cap mass caps
  intro nz S qCond p pp pc req mon irr bd o T
  have limit : alphabet mainD a N≤2^FifthWindowCase.topBits N := by
    apply le_trans _ cap
    unfold alphabet
    apply Nat.pow_le_pow_right (by decide)
    unfold AuxiliaryPrintedScales.bits
    apply Nat.ceil_mono
    have ha : a≤(2048:ℝ) := by norm_num [a,baseLevel,units,OneNorm.Auxiliary.base,OneNorm.Auxiliary.scale]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)) constants.2.2.1.le
  have rough (l : ℕ) (pr : l.Prime) (h : l≤alphabet mainD a N) : ¬l∣N := S.rough l pr (h.trans limit)
  have pcap := caps S.row S.registered S.q p S.qp pp req
  have tag : N.Coprime p := (Nat.coprime_of_dvd (fun l pr dv=>
    S.rough l pr ((Nat.le_of_dvd pp dv).trans (pcap.trans cap)))).symm
  have kind : S.q=1 ∨ S.q.Prime ∧ alphabet mainD a N≤S.q := by
    rcases qCond with eq|h
    · exact Or.inl eq
    · exact S.kind.imp_right (fun z=>⟨z.1,h⟩)
  obtain ⟨_,_,_,_,keep,rOrig,rAcc,tOrig,tAcc⟩:=
    printed S.row S.registered S.odd S.rough S.n S.q p S.degree pp tag pc kind req rough S.binary mon irr bd S.base o
  refine ⟨(mass S).1,?_⟩
  intro mp J K E
  have frac : fraction E=J.prob (fun z=>setup T z.1):=DisplayedAuxiliaryLawBridge.fractionExact S p o.ask mp
  have stay : 1/2≤J.prob (fun z=>setup T z.1):=frac ▸ keep
  have sp : 0<S.proposal.prob S.accepts := by
    have pos : 0<J.prob (fun z=>setup T z.1):=lt_of_lt_of_le (by norm_num) stay
    change 0<J.mean (fun z=>if setup T z.1 then 1 else 0) at pos
    have e:=PhysicalRootedLaw.mean (raw T) (mark T) mp (fun z=>if setup T z.1 then (1:ℝ) else 0)
    rw [show J.mean _=_ from e] at pos
    have c := (div_pos_iff_of_pos_right mp).mp pos
    change 0<T.proposal.prob T.accepts
    rw [LateAuxiliaryPhysicalLaw.acceptedMass]
    exact div_pos c (Nat.cast_pos.mpr S.qp)
  refine ⟨stay,sp,?_,?_,?_,?_⟩
  · have e := DisplayedAuxiliaryLawBridge.original S p o.ask mp (PhysicalDisplayedAuxiliaryGuarded.originalRatio (N:=N) E)
    refine (le_of_eq ?_).trans (e.symm.le.trans rOrig)
    apply J.congr
    intro z _
    change |LateAuxiliaryDeficientRatio.second (E.localLaw (place T z).1) (cellCount S p o.ask (place T z).1)-1|=_
    rw [cellCountExact S p o.ask mp (place T z).1]
    rfl
  · have e := DisplayedAuxiliaryLawBridge.accepted S p o.ask mp sp (PhysicalDisplayedAuxiliaryGuarded.acceptedRatio (N:=N) E)
    refine (le_of_eq ?_).trans (e.symm.le.trans rAcc)
    apply K.congr
    intro z _
    change |LateAuxiliaryDeficientRatio.second (onFibre E (place T z).1) (cellCount S p o.ask (place T z).1)-1|=_
    rw [cellCountExact S p o.ask mp (place T z).1]
    rfl
  · let F:=fun x=>if PhysicalDisplayedAuxiliaryGuarded.originalFailure (N:=N) E x then (1:ℝ) else 0
    have e:=DisplayedAuxiliaryLawBridge.original S p o.ask mp F
    refine (le_of_eq ?_).trans (e.symm.le.trans tOrig)
    unfold Law.prob
    apply J.congr
    intro z _
    apply ite_cond_congr
    dsimp only [realizedFailure,PhysicalDisplayedAuxiliaryGuarded.originalFailure]
    rw [cellCountExact S p o.ask mp (place T z).1]
    rfl
  · let F:=fun x=>if PhysicalDisplayedAuxiliaryGuarded.acceptedFailure (N:=N) E x then (1:ℝ) else 0
    have e:=DisplayedAuxiliaryLawBridge.accepted S p o.ask mp sp F
    refine (le_of_eq ?_).trans (e.symm.le.trans tAcc)
    unfold Law.prob
    apply K.congr
    intro z _
    apply ite_cond_congr
    dsimp only [realizedFailure,PhysicalDisplayedAuxiliaryGuarded.acceptedFailure]
    rw [cellCountExact S p o.ask mp (place T z).1]
    rfl

end PhysicalDisplayedAuxiliaryFibreOutcome
