module

public import LateInternalCountError
public import LateInternalProxyTail
public import LateInternalSiteStatistics
import all LateInternalCountError

@[expose] public section

/-! Astra 6.2. The fixed-threshold coefficient tail at the varying main
internal depths, separating only the rational reference overflow. -/
noncomputable section
namespace LateInternalStrongTail

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry LateInternalProfile
open LateInternalProxyAverage (siteSum proxySum)
open LateInternalCountError (potential hits)
open private parts from LateInternalCountError
open OriginalMainCalibration (Mode)
open FifthIncomingPublic (BaseFamily orderedOnMarks scaleOnMarks addOnMarks)
open LateInternalReferenceBudget (K scale)
open MainRoutedEarlyResidual (closePrice)
open PhysicalLateCountArithmetic (exceeds)
open NativeWeightedPooledCentre (primeBias)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 14000000
set_option maxRecDepth 25000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

private theorem point {Z U S R c : ℝ} (cp : 0<c) (parts : Z=R+U) :
    exceeds (c/100) (Z-S)≤
      (if 4*c<S then 1 else 0)+exceeds (S/800) (U-S)+(40000/c^2)*R^2 := by
  have up : exceeds (c/100) (Z-S)≤1 := by unfold exceeds;split <;> norm_num
  have p0 : 0≤exceeds (S/800) (U-S) := by unfold exceeds;split <;> norm_num
  have r0 : 0≤(40000/c^2)*R^2 := mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  by_cases big : 4*c<S
  · rw [if_pos big];linarith only [up,p0,r0]
  rw [if_neg big,zero_add]
  by_cases prox : S/800 < |U-S|
  · rw [show exceeds (S/800) (U-S)=1 from if_pos prox]; linarith only [up,r0]
  rw [show exceeds (S/800) (U-S)=0 from if_neg prox,zero_add]
  by_cases far : c/200 < |R|
  · have h := pow_le_pow_left₀ (div_nonneg cp.le (by norm_num : (0:ℝ)≤200)) far.le 2
    rw [sq_abs] at h
    have key : 1≤(40000/c^2)*R^2 := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (sq_pos_of_pos cp)).mpr
      nlinarith only [h,show (c/200)^2=c^2/40000 by ring]
    exact up.trans key
  · have h : |Z-S|≤c/100 := by
      rw [parts,add_sub_assoc]
      have a := abs_add_le R (U-S)
      have b := le_of_not_gt big
      have d := le_of_not_gt prox
      have e := le_of_not_gt far
      linarith only [a,b,d,e]
    rw [show exceeds (c/100) (Z-S)=0 from if_neg (not_lt.mpr h)]
    exact r0

def C : ℝ := 40000*(2*K^2)^2*(54+3*closePrice)

theorem price : ∀ᶠ N : ℕ in atTop,
    C*(D N)^(-7*B N)+6*(D N)^(-125*B N)≤(D N)^(-6*B N)/2 := by
  filter_upwards [Dtop.eventually_ge_atTop (2*(C+6)),geometry,IntegerInputScales.schedule 2]
    with N large geo sched
  have Dp:=zero_lt_one.trans_le geo.1
  have B1:=sched.2.2.2.2.1
  have small := rpow_le_rpow_of_exponent_le geo.1 (show -125*B N≤-7*B N by linarith only [B1])
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  calc
    _ ≤ (2*(C+6))*(D N)^(-7*B N) := by
      have e := mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ)≤6)
      linarith only [e]
    _ ≤ (D N)*(D N)^(-7*B N) := mul_le_mul_of_nonneg_right large (rpow_nonneg Dp.le _)
    _ = (D N)^(1+-7*B N) := by
      conv_lhs =>
        arg 1
        rw [←rpow_one (D N)]
      exact (rpow_add Dp _ _).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_le geo.1 (by linarith only [B1])

theorem coefficient {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (e₀ : ℕ→ℕ) (fit : ∀ᶠ N in atTop,eligible k N (e₀ N)) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ),n+2=mainDegree N →
      ∀q : Incoming k N,q.val≤2^e₀ N →
      ∀o : Mode (e₀ N) (cut k N (e₀ N)) ω ω0,(∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
      ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(A : BaseFamily N n (M N) B₂) (large : 64≤N.size),
      let e := e₀ N
      let c := scale k N e q.val o.ask
      let S := siteSum k N e o.ask (q:=q.val)
      let f := A.form
      let ν := FifthIncomingPublic.markedMean (NativeLateMainRootTape.originalSampler k N large) (M N) f (q:=q.val)
      0<c ∧ ν (fun Q r (s : ZMod q.val) xs=>
        exceeds (c/100) (potential k N e o.ask (f Q r) Q r s xs-S Q r s))≤
        (C+6)*(D N)^(-7*B N)+ν (fun Q r (s : ZMod q.val) _=>if 4*c<S Q r s then 1 else 0) := by
  filter_upwards [LateInternalResidual.original late rh grh e₀ fit ω ω0,
    LateInternalProxyTail.original late rh grh e₀ fit ω ω0,
    LateInternalReferenceBudget.selected rh grh late e₀ fit ω ω0,geometry,IntegerInputScales.schedule 2]
    with N signed prox refs geom sched
  intro n dn q qhi o rough B₂ irr mon bd A large e c S f ν
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let V := width k N e
  let m := childReference q.val (y N) (M N) V
  let b := LateInternalReferenceBudget.ceiling k N e q.val o.ask
  let Z := fun Q r (s : ZMod q.val) xs=>potential k N e o.ask (f Q r) Q r s xs
  let U := fun Q r (s : ZMod q.val) xs=>proxySum k N e o.ask (f Q r) Q r s (PhysicalFiniteSampler.decode (n+2) xs)
  let R := fun Q r (s : ZMod q.val) xs=>
    ∑v∈childBox q.val (y N) (M N) V Q r s,
      LateInternalConditional.residualValue (q:=q.val) (Q:=Q) (r:=r) k N e o.ask (f Q r) v
        (PhysicalFiniteSampler.decode (n+2) xs)
  let overThreshold := fun Q r (s : ZMod q.val) (_ : List (Option ℤ))=>if 4*c<S Q r s then (1:ℝ) else 0
  let badU := fun Q r (s : ZMod q.val) xs=>exceeds (S Q r s/800) (U Q r s xs-S Q r s)
  let target := fun Q r (s : ZMod q.val) xs=>exceeds (c/100) (Z Q r s xs-S Q r s)
  have arith := refs q.val o (incomingData q).1 (incomingData q).2.1.le qhi
  have cp : 0<c := arith.2.1
  have quad := orderedOnMarks (NativeLateMainRootTape.originalSampler k N large) (M N) f target
    (fun Q r s xs=>overThreshold Q r s xs+badU Q r s xs+(40000/c^2)*(R Q r s xs)^2)
    (fun Q _ r _ s xs mark=>by
      have eq : Z Q r s xs=R Q r s xs+U Q r s xs := by
        simp only [Z,potential,if_neg mark.2.1,U,R,V,parts]
      exact point cp eq)
  rw [addOnMarks,addOnMarks,scaleOnMarks] at quad
  have sb : ν (fun Q r s xs=>(R Q r s xs)^2)≤(54+3*closePrice)*(D N)^(-7*B N)*(m*b)^2 :=
    signed n dn q qhi o rough irr mon bd A large
  have ub : ν badU≤6*(D N)^(-125*B N) := prox n dn q qhi o A large
  have small : (D N)^(-125*B N)≤(D N)^(-7*B N) :=
    rpow_le_rpow_of_exponent_le geom.1 (by have B1:=sched.2.2.2.2.1;linarith only [B1])
  have u' := ub.trans (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ)≤6))
  have tend : (m*b)^2≤((2*K^2)*c)^2 :=
    pow_le_pow_left₀ ((exp_pos _).le.trans arith.2.2.1) arith.2.2.2.1 _
  have coef0 : 0≤(54+3*closePrice)*(D N)^(-7*B N) :=
    mul_nonneg (by norm_num [closePrice]) (rpow_nonneg (zero_le_one.trans geom.1) _)
  have cost : (40000/c^2)*ν (fun Q r s xs=>(R Q r s xs)^2)≤C*(D N)^(-7*B N) := by
    have nonnegative : 0≤40000/c^2 := div_nonneg (by norm_num) (sq_nonneg _)
    apply (mul_le_mul_of_nonneg_left (sb.trans (mul_le_mul_of_nonneg_left tend coef0)) nonnegative).trans_eq
    unfold C
    field_simp [cp.ne'] <;> ring
  change ν target≤ν overThreshold+ν badU+(40000/c^2)*ν (fun Q r s xs=>(R Q r s xs)^2) at quad
  exact ⟨cp,quad.trans (by linarith only [u',cost])⟩


theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (e₀ : ℕ→ℕ) (fit : ∀ᶠ N in atTop,eligible k N (e₀ N)) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ),n+2=mainDegree N →
      ∀q : Incoming k N,q.val≤2^e₀ N →
      ∀o : Mode (e₀ N) (cut k N (e₀ N)) ω ω0,(∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
      ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(A : BaseFamily N n (M N) B₂) (large : 64≤N.size),
      let e := e₀ N
      let c := scale k N e q.val o.ask
      let S := siteSum k N e o.ask (q:=q.val)
      let f := A.form
      let ν := FifthIncomingPublic.markedMean (NativeLateMainRootTape.originalSampler k N large) (M N) f (q:=q.val)
      0<c ∧
      ν (fun Q r (s : ZMod q.val) xs=>
        (potential k N e o.ask (f Q r) Q r s xs/c-S Q r s/c)^2)≤LateInternalCountError.rate N ∧
      ν (fun Q r (s : ZMod q.val) xs=>
        exceeds (c/100) (potential k N e o.ask (f Q r) Q r s xs-S Q r s))≤(C+7)*(D N)^(-7*B N) := by
  filter_upwards [coefficient late rh grh e₀ fit ω ω0,
    LateInternalCountError.original late rh grh e₀ fit ω ω0,
    LateInternalSiteStatistics.original late rh grh e₀ fit ω 1 ω0 zero_lt_one,
    FifthIncomingPooledBudget.parentDenominatorLower rh] with N tail sq site many
  intro n dn q qc o rough B₂ irr mon bd A large e c S f ν
  have square := sq n dn q qc o rough irr mon bd A large
  have coeff := tail n dn q qc o rough irr mon bd A large
  have good := (site q qc o n dn large f).2.2.2
  have main : ν (fun Q r (s : ZMod q.val) _=>if 4*c<S Q r s then 1 else 0)≤(D N)^(-7*B N) := by
    apply (orderedOnMarks (NativeLateMainRootTape.originalSampler k N large) (M N) f _ _ ?_).trans good
    intro Q hQ r _ s _ _
    change (if 4*c<S Q r s then 1 else 0)≤exceeds (1/100) (S Q r s/c-primeBias (M N) Q)
    split
    · rename_i high
      have bQ : primeBias (M N) Q≤2 := (LateAuxiliaryWeightedProjection.biasCap many.1 hQ).2
      have h : 4<S Q r s/c := (lt_div_iff₀ square.1).mpr high
      have g : 1/100 < |S Q r s/c-primeBias (M N) Q| := by
        linarith only [bQ,h,le_abs_self (S Q r s/c-primeBias (M N) Q)]
      simp only [exceeds,if_pos g,le_refl]
    · unfold exceeds
      split <;> norm_num
  exact ⟨square.1,square.2,coeff.2.trans (by linarith only [main])⟩

end LateInternalStrongTail
#print axioms LateInternalStrongTail.coefficient

#print axioms LateInternalStrongTail.original
