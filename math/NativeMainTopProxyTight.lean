module

public import NativeRoutedNarrow
public import NativeMainTopProxyAccuracy
public import NativeMainTopIncomingProxy
import all NativeMainTopIncomingProxy

@[expose] public section

/-! Astra 6.2. The tightened top proxy deviation on the original routed
mark uses the same actual exceptional tape and capped bad contribution. -/
noncomputable section
namespace NativeMainTopProxyTight
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainRoutedSchedule MainRoutedRational OriginalSignedRootTape
open FifthIncomingAllPrimes (Incoming incomingData)
open NativeMainTopIncomingProxy (points siteSum proxySum)
open NativeMainTopProxySites (pointProxy pointBad K)
open NativeMainTopDenominator (pointDensity)
open FifthIncomingPublic (originalSampler markedMean)
open NativeRoutedNarrow (proxyFail)
open private fibre from NativeMainTopIncomingProxy
open scoped Classical Topology BigOperators
set_option maxHeartbeats 7000000
set_option maxRecDepth 17000

private theorem double (a b : ℝ) : NativeMainTopIncomingProxy.fail a (2*b-a)=proxyFail a b := by
  unfold NativeMainTopIncomingProxy.fail proxyFail
  rw [show 2*b-a-a=2*(b-a) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have eq : (a/32 < 2*|b-a|)↔a/64 < |b-a| := by constructor <;> intro c <;> linarith only [c]
  by_cases t : a/64 < |b-a|
  · rw [if_pos (eq.mpr t),if_pos t]
  · rw [if_neg (fun ht=>t (eq.mp ht)),if_neg t]

private theorem pay : ∀ᶠ N : ℕ in atTop,
    128*(K N+2)*exp (-(70*ShortDescent.rate N))≤(D N)^(-7*B N) := by
  filter_upwards [NativeMainTopIncomingProxy.stretched 512 (by norm_num),
    Dtop.eventually (TiltedLimits.logBudget 193 (by norm_num : (0:ℝ)<13/100)),geometry]
    with N rate lg geo
  have dp := zero_lt_one.trans_le geo.1
  have aa : (D N)^(193:ℝ)≤exp (ShortDescent.rate N) := by
    rw [rpow_def_of_pos dp,exp_le_exp]
    change 193*log (D N)≤ShortDescent.rate N at lg
    linarith only [lg]
  have a1 : 1≤exp (ShortDescent.rate N) := one_le_exp (rpow_nonneg dp.le _)
  have m : 128*(K N+2)≤512*exp (ShortDescent.rate N) := by unfold K;linarith only [aa,a1]
  exact (mul_le_mul_of_nonneg_right m (exp_pos _).le).trans (by
    rw [mul_assoc,←exp_add,show ShortDescent.rate N+ -(70*ShortDescent.rate N)= -(69*ShortDescent.rate N) by ring]
    exact rate)

theorem original (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),route j=0 → Bands N j s → n+2=mainDegree N →
    ∀q : Incoming N,∀G : Polynomial (ZMod 2),∀A : FifthIncomingPublic.BaseFamily N n (M N) G,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    let P := lowEdge s
    @markedMean (originalSampler N large sp) (n+2) q.val ⟨(FifthIncomingAllPrimes.incomingData q).1.ne_zero⟩ (M N) A.form
      (fun Q r (t : ZMod q.val) xs=>proxyFail (siteSum N q.val P Q r t)
        (proxySum N q.val P Q r t (A.form Q r) (PhysicalFiniteSampler.decode (n+2) xs)))≤3*(D N)^(-7*B N) := by
  filter_upwards [NativeMainTopProxyAccuracy.physical rh (1/128) (by norm_num),NativeMainTopProxySites.physical rh,
    pay,FifthIncomingPooledBudget.parentDenominatorLower rh,IntegerInputScales.geometry]
    with N scalar rare pay count geo
  intro j s n top band deg q G A large sp P
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let f := A.form
  let F := fun Q r (t : ZMod q.val) (x : Fin (n+2)→ℤ)=>
    proxyFail (siteSum N q.val P Q r t) (proxySum N q.val P Q r t (f Q r) x)
  let η := (D N)^(-7*B N)
  let exc := exp (-(70*ShortDescent.rate N))
  have η0 : 0≤η := rpow_nonneg (zero_le_one.trans geo.1) _
  have jp : 0<N.size := (by decide : 0<64).trans_le large
  have K0 : 0≤K N+2 := add_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)) (by norm_num)
  have h := NativeRoutedMomentTools.conditionalOnMarks large sp f F (fun _ _ _=>η) (fun _ _ _=>η0)
    (fun Q hQ r hr t ht=>by
      obtain ⟨ep,mark,sites⟩ := rare j s n top band deg q G A Q hQ r hr t ht
      refine ⟨ep,mark,?_⟩
      let S := points N q.val P Q r t
      let d := pointDensity N q.val Q r
      let U := pointProxy N q.val Q r (f Q r)
      let bad := pointBad N q.val Q r (f Q r)
      let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) t
      have ast (v : ℕ×ℕ) (hv : v∈S) (x : Fin (n+2)→ℤ) :
          0<d v ∧ 0≤bad v x ∧ bad v x≤1 ∧ |U v x-d v|≤(1/128)*d v+(K N+2)*d v*bad v x :=
        scalar j s n top band q Q hQ r hr t v hv (f Q r) x
      have dv (v : ℕ×ℕ) (hv : v∈S) : 0<d v := (sites v hv).1
      have err (v : ℕ×ℕ) (hv : v∈S) : finiteMean N.size (ShortScorePhysicalWidth.sigma N) E (bad v)≤exc :=
        (sites v hv).2.1
      let U' := fun v x=>2*U v x-d v
      have near (v : ℕ×ℕ) (hv : v∈S) (x : Fin (n+2)→ℤ) :
          |U' v x-d v|≤d v/64+(2*(K N+2))*d v*bad v x := by
        change |2*U v x-d v-d v|≤_
        rw [show 2*U v x-d v-d v=2*(U v x-d v) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact (mul_le_mul_of_nonneg_left (ast v hv x).2.2.2 (by norm_num)).trans_eq (by ring)
      have b := fibre E jp sp ep S d U' bad (2*(K N+2)) exc (mul_nonneg (by norm_num) K0) (exp_pos _).le
        dv err (fun v hv x=>(ast v hv x).2.1) near
      have eq : (fun x=>NativeMainTopIncomingProxy.fail (∑v∈S,d v) (∑v∈S,U' v x))=F Q r t := by
        funext x
        dsimp only [U',F,siteSum,proxySum]
        rw [sum_sub_distrib,←mul_sum,double]
      rw [eq] at b
      exact b.trans ((show (64:ℝ)*(2*(K N+2))*exc=128*(K N+2)*exc by ring).le.trans pay))
  exact h.trans (mul_le_mul_of_nonneg_left
    (FifthChildRationalGrid.markedConst q.val (M N) count.2.2.1 η0) (by norm_num))

end NativeMainTopProxyTight
