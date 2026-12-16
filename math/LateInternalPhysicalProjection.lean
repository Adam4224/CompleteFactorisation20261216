module

public import LateInternalWeightedProjection
public import NativeLateMainJointFits
public import LateAuxiliaryRates

@[expose] public section

/-! Astra 6.2. The denominator projection on the actual incoming-root law of a moving main box, with an arbitrary fixed accuracy multiplier. -/
noncomputable section
namespace LateInternalPhysicalProjection
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open FifthOwnRationalPopulation (workScale timeTop scaleTop)
open NativeLateMainSchedule LateInternalGeometry NativeLateMainIncoming NativeLateMainRootTape
open NativeWeightedPooledCentre NativeWeightedRationalPoints
open FifthIncomingPublic (markedMean)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val:=⟨(incomingData q).1.ne_zero⟩

def rate (N : ℕ) (ω : ℝ) := exp (-(24/25:ℝ)*H N)/(8*ω^2)+8*(exp (-workScale N/100))^2

theorem price (ω K : ℝ) (ωp : 0<ω) (kp : 0<K) : ∀ᶠ N : ℕ in atTop,
    K*rate N ω≤(D N)^(-7*B N) := by
  let c:=1/(8*ω^2)+8
  have cp:0<c:=by dsimp only [c];positivity
  filter_upwards [LateAuxiliaryRates.expPrice (K*c) 0 (24/25) (mul_pos kp cp) (by norm_num) (by norm_num),
    timeTop.eventually_ge_atTop 0,scaleTop.eventually_ge_atTop 100] with N paid hn high
  have w:100*H N≤workScale N:=mul_le_mul_of_nonneg_right high hn
  have m:(exp (-workScale N/100))^2≤exp (-(24/25:ℝ)*H N):=by
    rw [pow_two,←exp_add];apply exp_le_exp.mpr;linarith only [w,hn]
  simp only [Real.rpow_zero,mul_one] at paid
  apply le_trans _ paid
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ kp.le
  dsimp only [rate,c]
  rw [add_mul,one_div,div_eq_inv_mul]
  linarith only [m]

def centre (k N e q : ℕ) (w : ℕ→ℝ):=
  scale q (M N) (childNumerators q (y N) (M N) (width k N e)) (childDenominatorsAt q (width k N e)) w

def total (k N e q Q r : ℕ) (s : ZMod q) (w : ℕ→ℝ) :=
  weighted (childBox q (y N) (M N) (width k N e) Q r s) w

theorem physical {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀e : ℕ,lower k N≤e → e≤upper k N →
    ∀q : Incoming k N,q.val≤2^e → ∀w : ℕ→ℝ,∀d : ℝ,0<d →
    (∀b∈childDenominatorsAt q.val (width k N e),ω*d≤w b ∧ w b≤d) →
    ∀n : ℕ,n+2=mainDegree N → ∀(large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      let a:=centre k N e q.val w
      let ν:=markedMean (originalSampler k N large) (M N) f (q:=q.val)
      let mass:=ν (fun _ _ _ _=>1)
      let g:=fun Q r (s : ZMod q.val)=>(total k N e q.val Q r s w/a-primeBias (M N) Q)^2
      0<a ∧ 1/8≤mass ∧ ν (fun Q r s _=>g Q r s)≤3*rate N ω := by
  filter_upwards [LateInternalWeightedProjection.paid late rh grh ω ω0,NativeLateMainMark.original late rh]
    with N result marking
  intro e lo hi q qc w d dp weight n dn large f a ν mass g
  have qq:=incomingData q
  letI : Fact q.val.Prime:=⟨qq.1⟩
  let W := fun b=>w b/d
  have caps (b) (hb:b∈childDenominatorsAt q.val (width k N e)):ω≤W b ∧ |W b|≤1:=by
    have h:=weight b hb
    have w0:=((mul_pos ω0 dp).le.trans h.1)
    exact ⟨(le_div_iff₀ dp).mpr h.1,(abs_of_nonneg (div_nonneg w0 dp.le)).trans_le ((div_le_one dp).mpr h.2)⟩
  obtain ⟨ap,energy⟩:=result e q.val lo hi qq.1 qq.2.1.le qc W caps
  let a':=centre k N e q.val W
  have ae:a=d*a':=PrintedMainWeightScale.determinantScale _ _ _ _ _ _ dp.ne'
  have a'p:0<a':=ap
  have eq (Q r : ℕ) (s : ZMod q.val) : g Q r s=(total k N e q.val Q r s W/a'-primeBias (M N) Q)^2:=by
    have wt:total k N e q.val Q r s w=d*total k N e q.val Q r s W:=PrintedMainWeightScale.countScale _ _ d dp.ne'
    dsimp only [g];rw [wt,ae,mul_div_mul_left _ _ dp.ne']
  have mark:=marking n dn q large f
  refine ⟨ae.symm ▸ mul_pos dp a'p,mark.1,?_⟩
  have h:=mark.2.2 g (fun _ _ _ _ _ _=>sq_nonneg _)
  have rational:FifthChildRationalGrid.markedMean q.val (M N) g≤rate N ω:=by
    have geq : g=(fun Q r s=>(total k N e q.val Q r s W/a'-primeBias (M N) Q)^2):=funext (fun Q=>funext (fun r=>funext (eq Q r)))
    rw [geq];exact energy
  exact h.trans (mul_le_mul_of_nonneg_left rational (by norm_num))
end LateInternalPhysicalProjection
#print axioms LateInternalPhysicalProjection.price
#print axioms LateInternalPhysicalProjection.physical
