module

public import DisplayedAuxiliaryFibrePrice
public import NativeAuxiliaryAcceptedDisintegrate
public import PhysicalLateAuxiliaryErrors
import all AuxiliaryPrintedNativeMoments

@[expose] public section

/-! Astra 6.2. Original and accepted realized moments for all twenty displayed
auxiliary windows, including depleted and singleton rational fibres. -/
noncomputable section
namespace PhysicalDisplayedAuxiliaryRealized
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
open DisplayedAuxiliaryEnergy
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Topology BigOperators
open private admissibleLabel from AuxiliaryPrintedNativeMoments
set_option maxHeartbeats 14000000
set_option maxRecDepth 25000

def ratio {Ω : Type*} {q M : ℕ} [NeZero q] (E : Experiment Ω q M) (x : Joint (q:=q) Ω) :=
  |fibreRatio E x.1-1|

def acceptedRatio {Ω : Type*} {q M : ℕ} [NeZero q] (E : Experiment Ω q M) (x : Joint (q:=q) Ω) :=
  |acceptedFibreRatio E x.1-1|

private def common (ω : ℝ) := 1+(2*AuxiliaryOuterBand.factor ω)/lowerConstant

private def budget (N : ℕ) (ω : ℝ) :=
  48*common ω*exp (-(3/(4*10^9):ℝ)*H N)+(1/(lowerConstant/2)^2)*rate N ω

private theorem budgetSmall (ω ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,budget N ω≤ε/16 := by
  obtain ⟨sq,power,_⟩:=PhysicalLateAuxiliaryErrors.decay 12
  have decay : Tendsto (fun N : ℕ=>exp (-(3/(4*10^9):ℝ)*H N)) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ=> (-(3/(4*10^9):ℝ))*H N) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (by norm_num)).mpr timeTop
    exact tendsto_exp_atBot.comp h
  have d1 := decay.const_mul (48*common ω)
  have d2 := (power.const_mul (4*(2*AuxiliaryOuterBand.factor ω)^2)).add (sq.const_mul 18)
  have d3 := d1.add (d2.const_mul (1/(lowerConstant/2)^2))
  have d : Tendsto (fun N=>budget N ω) atTop (𝓝 0) := by
    convert d3 using 1
    · funext N
      unfold budget rate
      ring
    · ring_nf
  exact (d.eventually (gt_mem_nhds (show 0<ε/16 by positivity))).mono (fun _ h=>h.le)

private theorem averageCost {q M : ℕ} [NeZero q] {P G : ℕ→(ℕ×ZMod q)→ℝ} {d e a b : ℝ}
    (hP : avg q M P≤d) (hG : avg q M G≤e) (ha : 0≤a) (hb : 0≤b) :
    avg q M (fun Q t=>a*P Q t+b*G Q t)≤a*d+b*e := by
  rw [avgAdd,avgScale,avgScale]
  exact add_le_add (mul_le_mul_of_nonneg_left hP ha) (mul_le_mul_of_nonneg_left hG hb)

def Result (R : Row) (ω : ℝ) (ω0 : 0<ω) (N : ℕ) (ε : ℝ) : Prop :=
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
    (1:ℝ)/2≤fraction E ∧ (original E).mean (ratio E)≤ε ∧ (law E).mean (acceptedRatio E)≤ε

theorem fixed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,Result R ω ω0 N ε := by
  filter_upwards [NativeAuxiliaryAcceptedAll.fixed rh grh row ω ω0,
    NativeAuxiliaryAcceptedInputs.labelData rh grh row ω ω0,
    AuxiliaryPrintedNativeMoments.original rh grh row ω ω0,
    AuxiliaryPrintedNativeMoments.meanAt rh grh row ω ω0,
    AuxiliaryEnvelopeAtPoint.original rh grh row ω ω0,
    AuxiliaryActualRationalLaw.overReference rh grh row,AuxiliaryActualBudget.trueReference rh row,
    DisplayedAuxiliaryEnergy.original rh grh row ω ω0,budgetSmall ω ε ep,timeTop.eventually_ge_atTop 0]
    with N accepted labelsData raw point envCompare rare refFloor energy small H0
  intro nz odd rough n q p inst deg pp tag pc kind req roughSmall B₂ mon irr bd base o M f
  obtain ⟨jp,env,wp,w0,keep,_,_,_,_,_,localMom⟩:=
    accepted odd rough n q p deg pp tag pc kind req roughSmall B₂ mon irr bd base o
  refine ⟨jp,env,wp,w0,keep,?_⟩
  let E := machine (q:=q) jp R p f o.ask env wp w0
  let W:=weight (q:=q) N f
  let takeMass:=fraction E
  let m:=ref R N q p
  let C:=AuxiliaryOuterBand.factor ω
  let h:ℝ:=1/10^9
  let k:=lowerConstant*(exp (h*H N)/m)/C
  let x:=1/(lowerConstant/2)^2
  let defPrice:=common ω*m*exp (-(h*H N))
  let poor:=fun Q (t : ℕ×ZMod q)=>if populated R N p Q t then (0:ℝ) else 1
  let goodEnergy:=fun Q (t : ℕ×ZMod q)=>if populated R N p Q t then
    let z : Address q:=⟨Q,t⟩
    W Q t*(E.localLaw z).mean (fun x=>(E.Z z x/centre R N p Q t o.ask-1)^2) else 0
  have a0 : 0<takeMass:=(by norm_num : (0:ℝ)<1/2).trans_le keep
  have cf : 0<C := (exp_pos _).trans_le (le_max_left _ _)
  have mFloor := refFloor q p pp kind req
  have mp : 0<m := (exp_pos _).trans_le mFloor
  have k0 : 0<k:=div_pos (mul_pos lowerConstant_pos (div_pos (exp_pos _) mp)) cf
  have wl : (1/8:ℝ)≤avg q M W := (raw n q p deg pp tag pc kind req roughSmall B₂ mon irr bd base o).1
  have md : 1≤m*exp (-(h*H N)):=by
    have gain : exp (h*H N)≤m := (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by norm_num [h] : h≤72/100) H0)).trans mFloor
    have u:=mul_le_mul_of_nonneg_right gain (exp_pos (-(h*H N))).le
    rwa [←exp_add,add_neg_cancel,exp_zero] at u
  have cost : 1+1/(k/2)≤defPrice:=by
    have eq : 1/(k/2)=(2*C/lowerConstant)*m*exp (-(h*H N)):=by
      dsimp only [k]
      rw [exp_neg]
      field_simp [mp.ne',cf.ne',lowerConstant_pos.ne',exp_ne_zero] <;> ring
    change _≤(1+2*C/lowerConstant)*m*exp (-(h*H N))
    rw [eq,add_mul,one_mul,add_mul]
    exact add_le_add md le_rfl
  have def0 : 0≤defPrice:=by
    dsimp only [defPrice,common]
    exact mul_nonneg (mul_nonneg (add_nonneg zero_le_one (div_nonneg (by positivity) lowerConstant_pos.le)) mp.le) (exp_pos _).le
  have x0 : 0≤x:=div_nonneg zero_le_one (sq_nonneg _)
  have pointwise (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      let z : Address q:=⟨Q,t⟩
      W Q t*|fibreRatio E z-1|≤(3*defPrice)*poor Q t+x*goodEnergy Q t ∧
      W Q t*(E.localLaw z).prob (E.A z)*|acceptedFibreRatio E z-1|≤
        (3*defPrice)*poor Q t+x*goodEnergy Q t := by
    intro z
    let P:=E.localLaw z
    let A:=E.A z
    let Z:=E.Z z
    let S:=centre R N p Q t o.ask
    let nV:ℝ:=(sites R N p Q t).card
    let L:=fun v c=>(test o.ask).read (FifthChildPointCase.value q Q t.1 (f Q t.1) v c)
    have hr : t.1∈offsets M := (mem_product.mp (mem_filter.mp ht).1).1
    have ad := admissibleLabel (kind.imp_right And.left) ht
    have ld := labelsData n q p deg pp tag kind req roughSmall B₂ mon irr bd base o Q hQ t ht
    have rn (x : Word) : 0≤Z x ∧ Z x≤nV:=tapeRange R N p f o.ask Q t x
    have fmean : lowerConstant*S≤P.mean Z := by
      have read : P.mean Z=finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (hits R N p f o.ask Q t.1 t.2) :=
        readMean jp (f Q t.1) t.2 ld.1 (hits R N p f o.ask Q t.1 t.2)
      rw [read]
      change lowerConstant*S≤finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (fun c=>∑v∈sites R N p Q t,L v c)
      rw [AuxiliarySquareExpansion.sum]
      dsimp only [S,centre]
      rw [mul_sum]
      exact sum_le_sum (point n q p deg pp tag kind req roughSmall B₂ mon irr bd base o Q hQ t.1 hr t.2 ad)
    have siteLower (v : ℕ×ℕ) (hv : v∈sites R N p Q t) : exp (h*H N)/m/C≤AuxiliaryLocalCount.density N q Q t.1 o.ask v := by
      apply (div_le_iff₀ cf).mpr
      rw [mul_comm (AuxiliaryLocalCount.density N q Q t.1 o.ask v) C]
      exact (AuxiliaryLocalCount.floor R N q p o.ask).trans (envCompare q p pp kind req o Q hQ t.1 hr t.2 v hv)
    have Slo : nV*(exp (h*H N)/m/C)≤S:=by
      have t := sum_le_sum (s:=sites R N p Q t) siteLower
      simpa only [sum_const,nsmul_eq_mul] using! t
    have kf : k*nV≤P.mean Z := by
      have y := mul_le_mul_of_nonneg_left Slo lowerConstant_pos.le
      exact (by dsimp only [k];convert y using 1; ring : k*nV≤lowerConstant*S).trans fmean
    have shift : P.prob A=0 ∨ P.mean Z/2≤(onFibre E z).mean Z := by
      by_cases unit : IsUnit (Q:ZMod N)
      · right
        have mv := (localMom Q hQ t ht unit).2
        have nn := P.mean_nonneg (fun w _=>(rn w).1)
        show P.mean Z/2≤(onFibre E z).mean Z
        linarith only [(abs_le.mp mv).1,nn]
      · exact Or.inl (forbiddenProbability _ _ unit)
    have pos (filled : populated R N p Q t) : 0<S :=
      (mul_pos ((half_pos mp).trans_le filled) (div_pos (div_pos (exp_pos _) mp) cf)).trans_le Slo
    have result := DisplayedAuxiliaryFibrePrice.point P A Z S k nV defPrice (W Q t)
      (populated R N p Q t) k0 rn fmean kf pos shift cost (w0 Q hQ t ht) ld.2.2.1
    by_cases filled : populated R N p Q t
    · simpa only [if_pos filled,poor,goodEnergy,zero_mul,mul_zero,zero_add] using! result
    · simpa only [if_neg filled,poor,goodEnergy,mul_one,mul_zero,add_zero] using! result
  have e : avg q M goodEnergy≤rate N ω:=
    energy n q p deg pp tag pc kind req roughSmall B₂ mon irr bd base o jp env wp w0
  have rare' : avg q M poor≤16*(exp ((1/(4*10^9):ℝ)*H N)/m) := by
    have eq : poor=AuxiliaryActualRationalLaw.failures q p (alphabet mainD a N) M (alphabet d (value R.width) N):=by
      funext Q t
      dsimp only [poor,populated,AuxiliaryActualRationalLaw.failures,AuxiliaryOriginalMoment.count,sites]
      change (if m/2≤((sites R N p Q t).card:ℝ) then (0:ℝ) else 1)=
        (if ((sites R N p Q t).card:ℝ)<m/2 then 1 else 0)
      by_cases h : m/2≤((sites R N p Q t).card:ℝ)
      · rw [if_pos h,if_neg (not_lt.mpr h)]
      · rw [if_neg h,if_pos (lt_of_not_ge h)]
    rw [eq]
    exact rare q p pp pc kind req
  have paid : avg q M (fun Q t=>(3*defPrice)*poor Q t+x*goodEnergy Q t)≤budget N ω:=by
    apply (averageCost rare' e (mul_nonneg (by norm_num : (0:ℝ)≤3) def0) x0).trans_eq
    have expEq : exp (-(h*H N))*exp ((1/(4*10^9):ℝ)*H N)=exp (-(3/(4*10^9):ℝ)*H N) := by
      rw [←exp_add]
      congr 1
      dsimp only [h];ring
    have exactPrice : (3*defPrice)*(16*(exp ((1/(4*10^9):ℝ)*H N)/m))=
        48*common ω*exp (-(3/(4*10^9):ℝ)*H N) := by
      dsimp only [defPrice]
      rw [←expEq]
      field_simp [mp.ne'] <;> ring
    rw [exactPrice]
    rfl
  have r := (avgMono (fun Q hQ t ht=>(pointwise Q hQ t ht).1)).trans paid
  have r' := (avgMono (fun Q hQ t ht=>(pointwise Q hQ t ht).2)).trans paid
  have den : ε/16≤ε*(avg q M W*takeMass) := by
    have hh:=mul_le_mul wl keep (by norm_num : (0:ℝ)≤1/2) wp.le
    nlinarith only [mul_le_mul_of_nonneg_left hh ep.le]
  constructor
  · rw [meanFormula]
    simp only [ratio,Law.mean_const]
    apply (div_le_iff₀ wp).mpr
    exact r.trans (small.trans (by nlinarith only [mul_le_mul_of_nonneg_left wl ep.le,ep]))
  · rw [NativeAuxiliaryAcceptedDisintegrate.lawMean E a0]
    simp only [acceptedRatio,Law.mean_const]
    apply (div_le_iff₀ a0).mpr
    apply (div_le_iff₀ wp).mpr
    exact r'.trans (small.trans (den.trans_eq (by ring)))

theorem simultaneous (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀R∈table,Result R ω ω0 N ε := by
  simp only [←List.mem_toFinset]
  exact (eventually_all_finset table.toFinset).mpr (fun R h=>fixed rh grh (List.mem_toFinset.mp h) ω ω0 ε ep)

end PhysicalDisplayedAuxiliaryRealized
