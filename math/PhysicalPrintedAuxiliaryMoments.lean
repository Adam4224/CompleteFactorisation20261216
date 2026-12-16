module

public import PhysicalPrintedAuxiliaryCount
public import PhysicalEarlyDeterministicMoments
import all PhysicalEarlyDeterministicMoments

@[expose] public section

/-! Astra 6.2. The first, second and relative second moments of every
displayed physical auxiliary request before and after setup. -/
noncomputable section
namespace PhysicalPrintedAuxiliaryMoments

open Filter Finset Real FiniteExpectation OriginalFieldLaw FifthIncoming
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliarySignedScales AuxiliaryDividedAnchors
open SamplingPrimeAcceptedAux (Setup)
open PrintedAuxiliaryPrimeLaw (data)
open LateAuxiliaryPhysicalLaw (raw mark setup)
open PrintedAuxiliaryDenominatorReference (weightedReference)
open OriginalMainCalibration (Mode)
open PhysicalEarlyDeterministicMoments (Fits)
open PhysicalJointPrimeMoments (second firstPos)
open PrintedAuxiliaryWeightedProjection (bias biasCap)
open scoped Classical Topology BigOperators
open private assemble from PhysicalEarlyDeterministicMoments
set_option maxHeartbeats 7200000
set_option maxRecDepth 22000

def Result (R : Row) (ω : ℝ) (ω0 : 0<ω) (N : ℕ) (ε : ℝ) : Prop :=
  ∀ (S : Setup N),S.row=R → (S.q=1 ∨ alphabet mainD a N≤S.q) →
    ∀(p : ℕ),0<p → p.Coprime S.q → requests S.row N S.q p →
    Irreducible S.binary → S.binary.Monic → S.binary.natDegree=S.n+2 →
    ∀o : Mode (parentExp S.row N) (exponent S.row N) ω ω0,
    let T:=data S
    let m:=PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)
    let v:=weightedReference S.row N S.q p o.ask
    let X:=PhysicalPrintedAuxiliaryCount.count S p o.ask
    0<v ∧ 0<m ∧ ∀ (mp : 0<m),
      let J:=PhysicalRootedLaw.rooted (raw T) (mark T) mp
      let K:=conditioned J (fun z=>setup T z.1)
      1/2≤J.prob (fun z=>setup T z.1) ∧ Fits J X v ε ∧ Fits K X v ε

theorem fixed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) 
    {R : Row} (row : R∈table) (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,Result R ω ω0 N ε := by
  obtain ⟨gap,dp,rad⟩:=PhysicalPrimeMomentTransfer.ratioRadius PhysicalJointPrimeMoments.first second ε firstPos ep
  let h:=min 1 (min gap ε/6)
  have hp : 0<h:=lt_min zero_lt_one (div_pos (lt_min dp ep) (by norm_num))
  have hu : h≤1:=min_le_left _ _
  have hh : 6*h≤min gap ε:=by linarith only [(min_le_right 1 (min gap ε/6) : h≤min gap ε/6)]
  have cost:=hh.trans (min_le_right gap ε)
  have size:=hh.trans (min_le_left gap ε)
  have ratio (a b : ℝ) (ma : |a-PhysicalJointPrimeMoments.first|≤6*h) (mb : |b-second|≤6*h) :=
    rad a b (ma.trans size) (mb.trans size)
  have ht := AuxiliaryFieldGeometry.heightTop d constants.1
  filter_upwards [PrintedAuxiliaryPrimeLaw.both rh h hp,
    PhysicalPrintedAuxiliaryCount.original rh grh row ω ω0 (h^2/2) (half_pos (sq_pos_of_pos hp)),
    ht.eventually_ge_atTop 32] with N prime rawCount M32
  intro S eq qlo p pp pq req irr mon bd o T m v X
  subst R
  let b:=fun z : PhysicalRootedLaw.Tape×ZMod S.q=>bias (height d N) z.1.1.1
  obtain ⟨pos,_mass,error⟩:=rawCount S rfl qlo p pp pq req mon irr bd o
  obtain ⟨mp,near⟩:=prime S
  refine ⟨pos,mp,?_⟩
  intro mh J K
  obtain ⟨half,j1,j2,k1,k2⟩:=near mh
  let b' := fun z : PhysicalRootedLaw.Tape×ZMod S.q=>SamplingPrimeThetaMoment.value (height d N) z.1.1.1
  have hQ (z : PhysicalRootedLaw.Tape×ZMod S.q) (hz : z∈J.support) : z.1.1.1∈fieldPrimes (height d N) :=
    (mem_product.mp (mem_sigma.mp (mem_product.mp hz).1).1).1
  have same (z : PhysicalRootedLaw.Tape×ZMod S.q) (hz : z∈J.support) : b z=b' z := by
    have pr:=(fieldPrimeData (hQ z hz)).1
    dsimp only [b,b',bias,SamplingPrimeThetaMoment.value]
    rw [Nat.totient_prime pr,Nat.cast_sub (Nat.one_le_of_lt pr.pos),Nat.cast_one]
  have bs (z : PhysicalRootedLaw.Tape×ZMod S.q) (hz : z∈J.support) : |b z|≤2 := by
    have u := biasCap M32 (hQ z hz)
    exact (abs_of_nonneg u.1).trans_le u.2
  have clean := PhysicalPrimeSetupTransfer.supported J (fun z=>setup T z.1)
  have Je : J.mean b=J.mean b' := J.congr same
  have Jq : J.mean (fun z=>(b z)^2)=J.mean (fun z=>(b' z)^2) :=
    J.congr fun z hz=>congrArg (fun x : ℝ=>x^2) (same z hz)
  have Ke : K.mean b=K.mean b' := K.congr fun z hz=>same z (clean hz)
  have Kq : K.mean (fun z=>(b z)^2)=K.mean (fun z=>(b' z)^2) :=
    K.congr fun z hz=>congrArg (fun x : ℝ=>x^2) (same z (clean hz))
  have e := error mh
  have ek : K.mean (fun z=>(X z/v-b z)^2)≤h^2 :=
    (PhysicalPrimeSetupTransfer.square J (fun z=>setup T z.1) (fun z=>X z/v) b (h^2/2) half e).trans_eq (by ring)
  exact ⟨half,assemble J X b v ε h pos hp hu cost ratio bs
    (by rw [Je];exact j1.le) (by rw [Jq];exact j2.le)
    (e.trans (div_le_self (sq_nonneg _) (by norm_num))),
    assemble K X b v ε h pos hp hu cost ratio (fun z hz=>bs z (clean hz))
      (by rw [Ke];exact k1.le) (by rw [Kq];exact k2.le) ek⟩

theorem allRows (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) 
    (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀R∈table,Result R ω ω0 N ε := by
  let T := (table).toFinset
  have each : ∀ R : T,∀ᶠ N : ℕ in atTop,Result R.val ω ω0 N ε :=
    fun R=>fixed rh grh (List.mem_toFinset.mp R.property) ω ω0 ε ep
  filter_upwards [eventually_all.mpr each] with N all
  intro R h
  exact all ⟨R,List.mem_toFinset.mpr h⟩


end PhysicalPrintedAuxiliaryMoments
#print axioms PhysicalPrintedAuxiliaryMoments.allRows
