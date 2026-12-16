module

public import LateAuxiliaryPhysicalCountFit
public import PhysicalLateAuxiliaryActual
public import PhysicalEarlyDeterministicMoments
import all PhysicalEarlyDeterministicMoments

@[expose] public section

/-! Astra 6.2. First, second and relative second moment of the actual
late auxiliary output, before and after the physical setup guard. -/
noncomputable section
namespace PhysicalLateAuxiliaryJointMoments

open Filter Finset Real FiniteExpectation OriginalFieldLaw
open FifthIncoming FifthIncomingPublic FifthWindowCase
open AuxiliaryPrintedScales LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryPrimeMoments LateAuxiliaryPhysicalLaw
open LateAuxiliaryProjectionReference (weightedReference)
open OriginalMainCalibration (Mode)
open PhysicalEarlyDeterministicMoments (Fits)
open PhysicalJointPrimeMoments (second firstPos)
open LateAuxiliaryWeightedProjection (bias biasCap)
open scoped Classical Topology BigOperators
open private assemble from PhysicalEarlyDeterministicMoments
set_option maxHeartbeats 7200000
set_option maxRecDepth 22000

private theorem baseLe {j : ℕ} (late : 12≤j) (N : ℕ) :
    baseCut j N≤alphabet mainD 2048 N := by
  unfold baseCut alphabet bits
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((baseRange late).2.trans (by norm_num)) (Nat.cast_nonneg _))
    (by norm_num [mainD])

private theorem ownSquare {j N : ℕ} (S : Setup j N) (q1 : S.q=1)
    (o : PhysicalPointTest.Request (exponent j S.row N)) :
    PhysicalRootedLaw.count (raw S.data) (mark S.data) (fun z=>
      (LateAuxiliaryPhysicalCountFit.count S.data S.p o z.1.1.1 z.1.1.2 z.2 z.1.2/
        weightedReference S.q S.p o-bias (fieldHeight j N) z.1.1.1)^2)=
    originalMean (fieldHeight j N) (fun Q a=>DyadicCoefficientDraw.tape (noise N) N.size (S.n+2)
      (fun xs=>(LateAuxiliaryPhysicalCountFit.count S.data S.p o Q a 0 xs/
        weightedReference S.q S.p o-bias (fieldHeight j N) Q)^2)) := by
  haveI : Subsingleton (ZMod S.q) := q1.symm ▸ (inferInstance : Subsingleton (ZMod 1))
  have z0 (z : PhysicalRootedLaw.Tape×ZMod S.data.q) : z.2=0 := Subsingleton.elim (α:=ZMod S.q) _ _
  simp_rw [z0]
  exact LateAuxiliaryPhysicalCountFit.ownNumerator S.data q1 (fun Q a xs=>
    (LateAuxiliaryPhysicalCountFit.count S.data S.p o Q a 0 xs/
      weightedReference S.q S.p o-bias (fieldHeight j N) Q)^2)

def Result (j : ℕ) (R : Row) (ω : ℝ) (ω0 : 0<ω) (N : ℕ) (ε : ℝ) : Prop :=
  ∀ (S : Setup j N),S.row=R → S.p.Coprime S.q →
    Irreducible S.binary → S.binary.Monic → S.binary.natDegree=S.n+2 →
    ∀o : Mode (parentExp j S.row N) (exponent j S.row N) ω ω0,
    let T:=S.data
    let m:=PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)
    let v:=weightedReference S.q S.p o.ask
    let X:=fun z : PhysicalRootedLaw.Tape×ZMod S.q=>
      LateAuxiliaryPhysicalCountFit.count T S.p o.ask z.1.1.1 z.1.1.2 z.2 z.1.2
    0<v ∧ 0<m ∧ ∀ (mp : 0<m),
      let J:=PhysicalRootedLaw.rooted (raw T) (mark T) mp
      let K:=conditioned J (fun z=>setup T z.1)
      1/2≤J.prob (fun z=>setup T z.1) ∧ Fits J X v ε ∧ Fits K X v ε

theorem fixed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {R : Row} (row : R∈table j) (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,Result j R ω ω0 N ε := by
  obtain ⟨d,dp,rad⟩:=PhysicalPrimeMomentTransfer.ratioRadius PhysicalJointPrimeMoments.first second ε firstPos ep
  let h:=min 1 (min d ε/6)
  have hp : 0<h:=lt_min zero_lt_one (div_pos (lt_min dp ep) (by norm_num))
  have hu : h≤1:=min_le_left _ _
  have hh : 6*h≤min d ε:=by linarith only [(min_le_right 1 (min d ε/6) : h≤min d ε/6)]
  have cost:=hh.trans (min_le_right d ε)
  have size:=hh.trans (min_le_left d ε)
  have ratio (a b : ℝ) (ma : |a-PhysicalJointPrimeMoments.first|≤6*h) (mb : |b-second|≤6*h) :=
    rad a b (ma.trans size) (mb.trans size)
  have ht := AuxiliaryFieldGeometry.heightTop (du j) (scalePos late R).2.1
  filter_upwards [LateAuxiliaryPrimePrices.actual late 1 zero_lt_one,
    LateAuxiliaryPhysicalPrimeMoments.both rh late h hp,
    PhysicalLateAuxiliaryActual.marked rh grh late row ω ω0 (h^2/2) (half_pos (sq_pos_of_pos hp)),
    PhysicalLateAuxiliaryActual.own rh grh late row ω ω0 (h^2/2) (half_pos (sq_pos_of_pos hp)),
    ht.eventually_ge_atTop 32,requestCaps late row] with N room prime marked own M32 caps
  intro S eq pq irr mon bd o T m v X
  subst R
  have basep : 0<baseCut j N := Nat.pow_pos (by decide)
  obtain ⟨large,_,_,top,_,_,_,_⟩:=room (baseCut j N) basep (baseLe late N)
  have R : ∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N :=
    fun l p small=>S.rough l p (small.trans top)
  have called := (caps S.q S.p S.qp S.ppos S.request).2.2
  have ptop := (room S.p S.ppos called).2.2.2.1
  have tag : N.Coprime S.p := (Nat.coprime_of_dvd (fun l pr dv=>
    S.rough l pr ((Nat.le_of_dvd S.ppos dv).trans ptop))).symm
  let b:=fun z : PhysicalRootedLaw.Tape×ZMod S.q=>bias (fieldHeight j N) z.1.1.1
  have error : 0<v ∧ ∀ (mp : 0<m),
      (PhysicalRootedLaw.rooted (raw T) (mark T) mp).mean (fun z=>(X z/v-b z)^2)≤h^2/2 := by
    rcases S.kind with one|⟨pr,lo⟩
    · have eqSquare := ownSquare S one o.ask
      have massOne : m=1 := by
        exact (unmarkedCount T one (fun _=>1)).trans ((raw T).mean_const 1)
      have us : 0<v ∧ originalMean (fieldHeight j N) (fun Q a=>DyadicCoefficientDraw.tape (noise N) N.size (S.n+2)
          (fun xs=>(LateAuxiliaryPhysicalCountFit.count T S.p o.ask Q a 0 xs/v-bias (fieldHeight j N) Q)^2))≤h^2/2 := by
        dsimp only [T,v]
        cases S with
        | mk pos odd rough n deg bin base row registered q kind p pp req env =>
          change q=1 at one
          subst q
          obtain ⟨vp,_tail,e⟩:=own n p deg pp tag req R bin irr mon bd base large env o
          rw [AuxiliaryCleanTape.tapeEq large] at e
          exact ⟨vp,e⟩
      refine ⟨us.1,?_⟩
      intro mp
      rw [PhysicalRootedLaw.mean,show PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)=m from rfl,massOne,div_one]
      exact eqSquare.le.trans us.2
    · letI : Fact S.q.Prime := ⟨pr⟩
      obtain ⟨vp,_ml,_mu,_tail,e⟩:=marked S.n S.q S.p S.degree S.ppos pq tag lo S.request R
        S.binary irr mon bd S.base large o
      have num := LateAuxiliaryPhysicalCountFit.maskedNumerator T S.p o.ask pr large
        (fun Q _ _ _ z=>(z/v-bias (fieldHeight j N) Q)^2)
      have den := LateAuxiliaryPhysicalCountFit.markedNumerator T pr large (fun _ _ _ _=>1)
      refine ⟨vp,?_⟩
      intro mp
      rw [PhysicalRootedLaw.mean,num,den]
      exact e
  obtain ⟨mp,near⟩:=prime S
  refine ⟨error.1,mp,?_⟩
  intro mh J K
  obtain ⟨half,j1,j2,k1,k2⟩:=near mh
  let b' := fun z : PhysicalRootedLaw.Tape×ZMod S.q=>SamplingPrimeThetaMoment.value (fieldHeight j N) z.1.1.1
  have hQ (z : PhysicalRootedLaw.Tape×ZMod S.q) (hz : z∈J.support) : z.1.1.1∈fieldPrimes (fieldHeight j N) :=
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
  have e := error.2 mh
  have ek : K.mean (fun z=>(X z/v-b z)^2)≤h^2 :=
    (PhysicalPrimeSetupTransfer.square J (fun z=>setup T z.1) (fun z=>X z/v) b (h^2/2) half e).trans_eq (by ring)
  exact ⟨half,assemble J X b v ε h error.1 hp hu cost ratio bs
    (by rw [Je];exact j1.le) (by rw [Jq];exact j2.le)
    (e.trans (div_le_self (sq_nonneg _) (by norm_num))),
    assemble K X b v ε h error.1 hp hu cost ratio (fun z hz=>bs z (clean hz))
      (by rw [Ke];exact k1.le) (by rw [Kq];exact k2.le) ek⟩

theorem allRows (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀R∈table j,Result j R ω ω0 N ε := by
  let T := (table j).toFinset
  have each : ∀ R : T,∀ᶠ N : ℕ in atTop,Result j R.val ω ω0 N ε :=
    fun R=>fixed rh grh late (List.mem_toFinset.mp R.property) ω ω0 ε ep
  filter_upwards [eventually_all.mpr each] with N all
  intro R h
  exact all ⟨R,List.mem_toFinset.mpr h⟩

end PhysicalLateAuxiliaryJointMoments
#print axioms PhysicalLateAuxiliaryJointMoments.fixed
#print axioms PhysicalLateAuxiliaryJointMoments.allRows
