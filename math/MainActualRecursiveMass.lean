module

public import MainPrintedWholeStep
public import MainActualDescentDepth

@[expose] public section

/-! Astra 6.2. Recursive badness on one public field, with children
and parents evaluated on the same realized coefficient tape. -/
noncomputable section
namespace MainActualRecursiveMass
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalPhysicalEndpoint OriginalMainRootedResidual MainNativeBandCalibration
open OriginalMainLocalCount FifthIncomingPublic MainSelectedBand MainReciprocalChildSum MainParentChildExchange
open MainActualDescentDepth MainPrintedCapPartition
open scoped Classical Topology BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev Mask := (p : ℕ)→MarkFunction p Prop

def extend {N n : ℕ} (e : ℕ) (A : BaseFamily N n) (bad : Mask) : Mask := fun p =>
  if p≤2^step N e then bad p else
    if hp : p.Prime then
      letI : NeZero p := ⟨hp.ne_zero⟩
      fails (e:=e) (printedTheta N e) A (fun q=>bad q.val) (fun _ _ _ _=>NumericalPrimeBands.bad p)
    else fun _ _ _ _=>True

def label {N n : ℕ} (u : Sampler) (A : BaseFamily N n) (bad : Mask) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    letI : NeZero p := ⟨hp.ne_zero⟩
    MainPrintedDirectFailure.mass u (M N) (fieldForm A) (bad p)
  else 0

def total {N n : ℕ} (e : ℕ) (u : Sampler) (A : BaseFamily N n) (bad : Mask) : ℝ :=
  bandMass (baseBits N) e (label u A bad)

def recognitionCost (N : ℕ) := 3*(65536/(1-NumericalPrimeBands.ratio))*exp (-(H N)/8)
def gridCost (N e : ℕ) := (3+2*MainMarkedGridException.constant)*(D N)^(-6*B N)*(1+log ((2^e:ℕ):ℝ))
def residualCost (N : ℕ) := chargeConstant*(D N)^(137:ℝ)*(D N)^(-(7/2:ℝ)*B N)
def gain (N : ℕ) := 1+chargeConstant*(D N)^(17135:ℝ)
def unitCost (N e : ℕ) := recognitionCost N + gridCost N e + residualCost N

private theorem labelPrime {N n p : ℕ} (u : Sampler) (A : BaseFamily N n) (bad : Mask) (hp : p.Prime) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    label u A bad p=MainPrintedDirectFailure.mass u (M N) (fieldForm A) (bad p) := by
  simp only [label,dif_pos hp]

private theorem childSum {N n e : ℕ} (u : Sampler) (A : BaseFamily N n) (bad : Mask) :
    total (step N e) u A bad=
      ∑q : ChildPrime N e (printedTheta N e),label u A bad q.val := by
  let S := childPrimes N e (printedTheta N e)
  change (∑p∈S,label u A bad p)=_
  rw [show (univ : Finset (ChildPrime N e (printedTheta N e)))=S.attach from univ_eq_attach _]
  exact (sum_attach S (label u A bad)).symm

theorem oneStep (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ n e : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
    ∀(A : BaseFamily N n) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N) (bad : Mask),
    let u := originalSampler N large sp
    total e u A (extend e A bad)≤unitCost N e + gain N*total (step N e) u A bad := by
  filter_upwards [MainPrintedWholeStep.numerical rh grh,printedStep] with N native cut
  intro n e deg elo ehi rough A large sp bad u
  let θ := printedTheta N e
  let J := valid N e θ
  let P := fun k => ParentPrime k
  let C := ChildPrime N e θ
  let S := fun (k : ℕ) (p : P k) =>
    letI : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
    markedMean (q:=p.val) u (M N) (fieldForm A) (fun Q r s xs =>
      if fails (e:=e) θ A (fun q=>bad q.val) (fun _ _ _ _=>NumericalPrimeBands.bad p.val) Q r s xs
      then 1/(p.val:ℝ) else 0)
  have h := native n e deg elo ehi rough A large sp (fun q=>bad q.val)
  let E := ∑q : C,
    letI : NeZero q.val := ⟨(childData q).1.ne_zero⟩
    MainPrintedDirectFailure.mass u (M N) (fieldForm A) (bad q.val)
  have Eeq : total (step N e) u A bad=E := by
    rw [childSum]
    exact sum_congr rfl (fun q _=>labelPrime u A bad (childData q).1)
  have carry : (∑q : C,label u A (extend e A bad) q.val)=E := by
    refine sum_congr rfl ?_
    intro q _
    have m := (childData q)
    rw [labelPrime u A (extend e A bad) m.1]
    have lim : q.val≤2^step N e := m.2.2
    simp only [extend,if_pos lim]
  have parents : (∑k∈J,∑p∈parentBand k,label u A (extend e A bad) p)=∑k∈J,∑p : P k,S k p := by
    apply sum_congr rfl
    intro k hk
    rw [show (univ : Finset (P k))=(parentBand k).attach from univ_eq_attach _,
        ←sum_attach (parentBand k) (label u A (extend e A bad))]
    apply sum_congr rfl
    intro p _
    obtain ⟨rng,pr⟩ := mem_filter.mp p.property
    have lim : 2^step N e<p.val :=
      (Nat.pow_le_pow_right (by decide) (mem_Ico.mp hk).1).trans_lt (mem_Ioc.mp rng).1
    letI : NeZero p.val := ⟨pr.ne_zero⟩
    rw [labelPrime u A (extend e A bad) pr]
    simp only [extend,if_neg (not_le.mpr lim),dif_pos pr]
    exact (MainPrintedDirectFailure.weighted u (M N) (fieldForm A) _).symm
  have partition := MainPrintedCapPartition.printed N e θ (le_max_left _ _) (cut e elo ehi).2.2.1
    (label u A (extend e A bad))
  change total e u A (extend e A bad)=(∑q : C,label u A (extend e A bad) q.val)+
    ∑k∈J,∑p∈parentBand k,label u A (extend e A bad) p at partition
  rw [carry,parents] at partition
  change E+(∑k∈J,∑p : P k,S k p)≤recognitionCost N+gridCost N e +gain N*E+residualCost N at h
  rw [partition,Eeq]
  dsimp only [unitCost]
  linarith only [h]

end MainActualRecursiveMass
#print axioms MainActualRecursiveMass.oneStep
