module

public import PhysicalLateAuxiliaryProxyFluctuation
public import PhysicalAuxiliaryObservedMix
public import NativeMainEarlyIncomingProxy

@[expose] public section

/-! Astra 6.2. A conditional proxy tail at the actual reference in each limiting-row fibre, including empty fibres. -/
noncomputable section
namespace PhysicalLateAuxiliaryProxyTail
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryProjectionReference (weightedReference)
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open AuxiliaryCompletedLaw (expectation)
open OriginalMainProxyConcentration (order error)
open LateAuxiliaryPhysicalCentre (siteSum)
open PhysicalLateAuxiliaryProxyFluctuation (observable)
open scoped Classical Topology BigOperators
set_option maxRecDepth 19000
set_option maxHeartbeats 5200000

def fail (S U : ℝ) : ℝ:=if S/64 < |U-S| then 1 else 0

theorem field (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j) {R : Row} (row : R∈table j)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n q p Q a : ℕ) [NeZero q],n+2=fieldDegree j N → 0<p →
    (q=1 ∨ q.Prime ∧ baseCut j N≤q) → requests j R N q p →
    Q∈fieldPrimes (fieldHeight j N) → a∈offsets (fieldHeight j N) →
    ∀(B₂ : Polynomial (ZMod 2)) (base : BaseFamily N n (fieldHeight j N) B₂),
    ∀s : ZMod q,(q=1 ∨ admissible q Q a s) →
    ∀o : Mode (parentExp j R N) (exponent j R N) ω ω0,
    let f:=base.form Q a
    let S:=siteSum q p Q a s o.ask
    let Z:=observable p Q a s f o.ask
    expectation (Q:=Q) (r:=a) N f s (fun x=>fail S (Z x))≤3*(D N)^(-7*B N):=by
  filter_upwards [PhysicalLateAuxiliaryProxyMoments.field rh grh late row ω ω0,NativeMainEarlyIncomingProxy.prices,
    InputDegreeScale.sizeTop.eventually_gt_atTop 0,geometry] with N bound prices jp geo
  intro n q p Q a inst deg pp cond req hQ ha B₂ base s adm o f S Z
  let k:=order N
  let T:=LateAuxiliaryPhysicalCentre.points (j:=j) (r:=R) (N:=N) q p Q a s
  have d0 : 0≤(D N)^(-7*B N):=rpow_nonneg (zero_le_one.trans geo.1) _
  have empty (ss : S=0) (zz : ∀x,Z x=0) : expectation (Q:=Q) (r:=a) N f s (fun x=>fail S (Z x))≤3*(D N)^(-7*B N):=by
    simp only [ss,zz,fail,zero_div,sub_zero,abs_zero,lt_self_iff_false,if_false,AuxiliaryCompletedLaw.constant]
    positivity
  by_cases bad : Q∣N
  · exact empty (if_pos bad) (fun _=>if_pos bad)
  by_cases pop : T.Nonempty
  · obtain ⟨mp,sp,est⟩:=bound n q p Q a deg pp cond req hQ ha B₂ base s adm o k le_rfl pop
    have pos : 0<S:=by simpa only [S,siteSum,if_neg bad] using! sp
    have rel : expectation (Q:=Q) (r:=a) N f s (fun x=>|Z x/S-1|^k)≤3*(error N)^k:=by
      simpa only [Z,S,observable,siteSum,if_neg bad] using! est
    have point (x) : fail S (Z x)≤(64:ℝ)^k*|Z x/S-1|^k:=by
      unfold fail
      split
      · rename_i h
        rw [show Z x/S-1=(Z x-S)/S by field_simp [pos.ne'],abs_div,abs_of_pos pos,←mul_pow,←mul_div_assoc]
        have one : 1≤64*|Z x-S|/S:=(le_div_iff₀ pos).mpr (by linarith only [h])
        simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) one k
      · positivity
    have mk:=AuxiliaryCompletedLaw.mono (Q:=Q) (r:=a) jp f s mp point
    rw [AuxiliaryCompletedLaw.scale] at mk
    apply mk.trans ((mul_le_mul_of_nonneg_left rel (by positivity)).trans ?_)
    change (64:ℝ)^k*(2*(error N)^k)≤2*(D N)^(-7*B N) at prices
    linarith only [prices]
  · have emptyT:=not_nonempty_iff_eq_empty.mp pop
    apply empty
    · simp only [S,siteSum,if_neg bad,←show T=LateAuxiliaryPhysicalCentre.points (j:=j) (r:=R) (N:=N) q p Q a s from rfl,emptyT,sum_empty]
    · intro x
      simp only [Z,observable,if_neg bad,←show T=LateAuxiliaryPhysicalCentre.points (j:=j) (r:=R) (N:=N) q p Q a s from rfl,emptyT,sum_empty]
end PhysicalLateAuxiliaryProxyTail
#print axioms PhysicalLateAuxiliaryProxyTail.field
