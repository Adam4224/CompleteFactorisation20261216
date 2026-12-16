module

public import NativeAuxiliaryAcceptedTail
import all NativeAuxiliaryAcceptedTail

@[expose] public section

/-! Astra 6.2. Original and accepted realized half-tail bounds for the
displayed auxiliary rows, with zero realized means counted as failure. -/
noncomputable section
namespace PhysicalDisplayedAuxiliaryHalf
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryOriginalMoment AuxiliaryTaggedEnergy AuxiliarySignedScales AuxiliaryDividedAnchors
open OriginalMainCalibration PhysicalPointTest AuxiliaryFiniteTransfer
open AuxiliarySquareExpansion (mass)
open AuxiliaryPrintedNativeMoments (hits weight lowerConstant lowerConstant_pos)
open NativeAuxiliaryAcceptedCount NativeAuxiliaryAcceptedTransfer
open NativeAuxiliaryAcceptedMeasure (Address Joint)
open NativeAuxiliaryAcceptedInputs NativeAuxiliaryAcceptedGuards PhysicalAcceptedMoments
open FiniteExpectation OriginalFieldLaw
open scoped Classical Topology BigOperators
open private localShift readThird from NativeAuxiliaryAcceptedTail
set_option maxHeartbeats 13500000
set_option maxRecDepth 21000

def failure {Ω : Type*} (P : Law Ω) (Z : Ω→ℝ) (x : Ω) : Prop :=
  P.mean Z=0 ∨ P.mean Z/2 < |Z x-P.mean Z|

private theorem probabilityOne {Ω : Type*} (P : Law Ω) (E : Ω→Prop) : P.prob E≤1 :=
  (P.mono (g:=fun _=>1) (fun _ _=>by split <;> norm_num)).trans_eq (P.mean_const 1)

private theorem avgFee {q M : ℕ} [NeZero q] (s g w : ℕ→(ℕ×ZMod q)→ℝ) (d e : ℝ)
    (sg : ∀Q∈fieldPrimes M,∀t∈labels q M Q,s Q t≤w Q t+3*g Q t)
    (hs : avg q M w≤d) (hg : avg q M g≤e) :
    avg q M s≤d+3*e := by
  have m:=avgMono sg
  rw [avgAdd,avgScale] at m
  exact m.trans (add_le_add hs (mul_le_mul_of_nonneg_left hg (by norm_num)))

def Result (R : Row) (ω : ℝ) (ω0 : 0<ω) (N : ℕ) : Prop :=
    ∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀(n q p : ℕ) [NeZero q],n+2=degree d N → 0<p → N.Coprime p → p.Coprime q →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    (∀l : ℕ,l.Prime → l≤alphabet mainD a N → ¬l∣N) →
    ∀(B₂ : Polynomial (ZMod 2)),B₂.Monic → Irreducible B₂ → B₂.natDegree=n+2 →
    ∀(base : FifthIncomingPublic.BaseFamily N n (height d N) B₂)
      (o : Mode (parentExp R N) (exponent R N) ω ω0),
    let M := height d N
    let f := base.form
    ∃ (jp : 0<N.size) (env : 0<envSize M) (wp : 0<avg q M (weight N f))
      (w0 : ∀Q∈fieldPrimes M,∀t∈labels q M Q,0≤weight N f Q t),
    let E := machine (q:=q) jp R p f o.ask env wp w0
    1/2≤fraction E ∧
      (original E).prob (fun x=>failure (E.localLaw x.1) (E.Z x.1) x.2)≤(D N)^(-3*B N)/2 ∧
      (law E).prob (fun x=>failure (onFibre E x.1) (E.Z x.1) x.2)≤(D N)^(-3*B N)

theorem fixed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,Result R ω ω0 N := by
  let c:=AuxiliaryObservedHalfTail.constant ω
  filter_upwards [NativeAuxiliaryAcceptedAll.fixed rh grh row ω ω0,
    NativeAuxiliaryThirdTail.original rh grh row ω ω0,labelData rh grh row ω ω0,
    AuxiliaryPrintedNativeMoments.original rh grh row ω ω0,
    AuxiliaryActualRationalLaw.actual rh grh row,AuxiliaryActualBudget.trueReference rh row,
    OriginalWeightedExcess.exponentialReserve 3 1 (71/100) (by norm_num) (by norm_num) (by norm_num),
    Dtop.eventually_ge_atTop (max 1536 (32*c)), OriginalWeightedExcess.reserveTop.eventually_ge_atTop 1,geometry]
    with N accepted third supported rawMom rare floor extra big B1 geo
  intro nz odd rough n q p inst deg pp tag pc kind req roughSmall B₂ mon irr bd base o M f
  obtain ⟨jp,env,wp,w0,keep,_,_,_,_,_,localMom⟩:=
    accepted odd rough n q p deg pp tag pc kind req roughSmall B₂ mon irr bd base o
  refine ⟨jp,env,wp,w0,keep,?_⟩
  let E := machine (q:=q) jp R p f o.ask env wp w0
  let Z:=hits (q:=q) R N p f o.ask
  let W:=weight (q:=q) N f
  let m:=ref R N q p
  let y:=alphabet mainD a N
  let V:=alphabet d (value R.width) N
  let S:=fun Q t=>W Q t*NativeAuxiliaryThirdTail.indicator (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (Z Q t.1 t.2)
  let bad:=AuxiliaryActualRationalLaw.failures q p y M V
  let dN:=(D N)^(-3*B N)
  have d0 : 0≤dN:=rpow_nonneg (zero_le_one.trans geo.1) _
  have a0:0<fraction E:=(by norm_num : (0:ℝ)<1/2).trans_le keep
  have wl : (1/8:ℝ)≤avg q M W := (rawMom n q p deg pp tag pc kind req roughSmall B₂ mon irr bd base o).1
  have mp : 0<m := (exp_pos _).trans_le (floor q p pp kind req)
  have dPay : c*(D N)^(-6*B N)≤dN/32:=by
    have cD := (le_max_right (1536:ℝ) (32*c)).trans big
    have x : 32*c≤(D N)^(3*B N):=
      cD.trans ((rpow_one _).ge.trans (rpow_le_rpow_of_exponent_le geo.1 (by linarith only [B1])))
    have debt := mul_le_mul_of_nonneg_right x (rpow_nonneg (zero_le_one.trans geo.1) (-6*B N))
    rw [←rpow_add (zero_lt_one.trans_le geo.1),show 3*B N+ -6*B N= -3*B N by ring] at debt
    dsimp only [dN]
    nlinarith only [debt]
  have rareBound : avg q M bad≤16*exp (-(71/100:ℝ)*H N) := (rare q p pp pc kind req).1
  have ePay : 3*(16*exp (-(71/100:ℝ)*H N))≤dN/32:=by
    have pr : (1536:ℝ)≤D N:=(le_max_left _ _).trans big
    have e : exp (-(71/100:ℝ)*H N)≤dN/D N:=by
      have ep : exp (-(71/100:ℝ)*H N)≤(D N)^(-(3*B N+1)):=by simpa only [neg_mul] using extra
      apply ep.trans
      dsimp only [dN]
      rw [neg_add,rpow_add (zero_lt_one.trans_le geo.1),neg_mul,rpow_neg_one,←div_eq_mul_inv]
    have u := e.trans (div_le_div_of_nonneg_left d0 (by norm_num) pr)
    nlinarith only [u]
  have thirdBound : avg q M S≤c*(D N)^(-6*B N):=(third n q p deg pp tag pc kind req roughSmall B₂ mon irr bd base o).1
  have localBound (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      let z : Address q:=⟨Q,t⟩
      W Q t*(E.localLaw z).prob (failure (E.localLaw z) (E.Z z))≤S Q t+3*bad Q t ∧
      W Q t*(E.localLaw z).prob (E.A z)*(onFibre E z).prob (failure (onFibre E z) (E.Z z))≤S Q t+3*bad Q t := by
    intro z
    let P:=E.localLaw z
    let A:=E.A z
    let X:=E.Z z
    let n₀ := AuxiliaryOriginalMoment.count q p y M V Q t
    let third := P.prob (fun x=>P.mean X/3 < |X x-P.mean X|)
    have data := supported n q p deg pp tag kind req roughSmall B₂ mon irr bd base o Q hQ t ht
    have wN : 0≤W Q t:=w0 Q hQ t ht
    have thirdEq : S Q t=W Q t*third:=by
      exact congrArg (fun u : ℝ=> W Q t*u)
        (readThird jp (f Q t.1) t.2 data.1 (Z Q t.1 t.2)).symm
    have p0 : 0≤P.prob A:=P.mean_nonneg (fun _ _=>by split <;> norm_num)
    by_cases enough : m/2≤n₀
    · have k0 : 0<lowerConstant*exp (-H N):=mul_pos lowerConstant_pos (exp_pos _)
      have lo : lowerConstant*exp (-H N)*n₀≤P.mean X:=data.2.2.2.trans_eq
        (readMean jp (f Q t.1) t.2 data.1 (Z Q t.1 t.2)).symm
      have mu0 : 0<P.mean X:=(mul_pos k0 ((half_pos mp).trans_le enough)).trans_le lo
      have bad0 : bad Q t=0:=if_neg (not_lt.mpr enough)
      rw [thirdEq,bad0,mul_zero,add_zero]
      refine ⟨mul_le_mul_of_nonneg_left (P.prob_mono ?_) wN,?_⟩
      · intro x _ h
        have h' := h.resolve_left mu0.ne'
        linarith only [h',mu0]
      · rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ wN
        by_cases unit : IsUnit (Q:ZMod N)
        · have move := (localMom Q hQ t ht unit).2
          have ac : 0<(onFibre E z).mean X:=by linarith only [(abs_le.mp move).1,mu0]
          change P.prob A*(onFibre E z).prob (failure (onFibre E z) X)≤third
          have eq : failure (onFibre E z) X=(fun x=>(onFibre E z).mean X/2 < |X x-(onFibre E z).mean X|):=by
            funext x
            simp only [failure,ac.ne',false_or]
          rw [eq]
          exact localShift P A X move
        · have az : P.prob A=0:=forbiddenProbability _ _ unit
          change P.prob A*(onFibre E z).prob (failure (onFibre E z) X)≤third
          rw [az,zero_mul]
          exact P.mean_nonneg (fun _ _=>by split <;> norm_num)
    · have hbad : bad Q t=1:=if_pos (lt_of_not_ge enough)
      have tn : 0≤third:=P.mean_nonneg (fun _ _=>by split <;> norm_num)
      rw [thirdEq,hbad,mul_one]
      have s0 : 0≤W Q t*third:=mul_nonneg wN tn
      have one' : P.prob A*(onFibre E z).prob (failure (onFibre E z) X)≤1:=
        (mul_le_of_le_one_right p0 (probabilityOne _ _)).trans (probabilityOne _ _)
      refine ⟨?_,?_⟩
      · exact ((mul_le_of_le_one_right wN (probabilityOne _ _)).trans data.2.2.1).trans (le_add_of_nonneg_left s0)
      · rw [mul_assoc]
        exact ((mul_le_of_le_one_right wN one').trans data.2.2.1).trans (le_add_of_nonneg_left s0)
  have raw := (avgFee _ bad S _ _ (fun Q hQ t ht=>(localBound Q hQ t ht).1) thirdBound rareBound).trans
    (show c*(D N)^(-6*B N)+3*(16*exp (-(71/100:ℝ)*H N))≤dN/16 by linarith only [dPay,ePay])
  have acc := (avgFee _ bad S _ _ (fun Q hQ t ht=>(localBound Q hQ t ht).2) thirdBound rareBound).trans
    (show c*(D N)^(-6*B N)+3*(16*exp (-(71/100:ℝ)*H N))≤dN/16 by linarith only [dPay,ePay])
  refine ⟨?_,?_⟩
  · rw [Law.prob,meanFormula]
    apply (div_le_iff₀ wp).mpr
    exact raw.trans (by nlinarith only [mul_le_mul_of_nonneg_left wl d0,d0])
  · rw [NativeAuxiliaryAcceptedDisintegrate.probability E a0]
    apply (div_le_iff₀ a0).mpr
    apply (div_le_iff₀ wp).mpr
    have h := mul_le_mul keep wl (by norm_num : (0:ℝ)≤1/8) a0.le
    exact acc.trans (by nlinarith only [mul_le_mul_of_nonneg_left h d0])

theorem simultaneous (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀R∈table,Result R ω ω0 N := by
  simp only [←List.mem_toFinset]
  exact (eventually_all_finset table.toFinset).mpr (fun R h=>fixed rh grh (List.mem_toFinset.mp h) ω ω0)

end PhysicalDisplayedAuxiliaryHalf
