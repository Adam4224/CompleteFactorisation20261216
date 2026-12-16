module

public import PrintedMainReferenceBudget
public import PrintedMainWeightedProjection
public import PrintedMainSignedAndProxy

@[expose] public section

/-! Astra 6.2. The denominator-weighted rational centre for the same
displayed physical main point set, averaged over all original tags. -/
noncomputable section
namespace PrintedMainPhysicalCentre

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalMainLocalCount PhysicalPointTest
open NativeWeightedPooledCentre (primeBias)
open NativeWeightedRationalPoints (weighted)
open PrintedMainReferenceBudget
open PrintedMainSignedAndProxy (siteSum)
open PrintedMainDenominatorReference (weight)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 20500

theorem weightedNear (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω η : ℝ) (ω0 : 0<ω) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀(e q : ℕ) (θ : ℝ) (o : Mode e (next N e θ) ω ω0),
      baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
      0<q → q≤2^e →
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,
      let X:=childBox q (y N) (M N) (internalWidth N e) Q r s
      |siteSum o.ask Q r s-weighted X (weight N e q θ o.ask)|≤η*weighted X (weight N e q θ o.ask) := by
  filter_upwards [PrintedMainDenominatorReference.siteSharp rh grh ω η ω0 ep,
    OriginalMainPhysicalVolume.integerSize] with N sharp size
  intro e q θ o elo ehi θp θhi step qp qhi Q hQ r hr s X
  unfold siteSum weighted
  rw [←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro v hv
  let U := AuxiliaryEnvelopeAtPoint.site (FifthChildAlgebra.pointData s hQ hr hv)
  have Vp : 0< internalWidth N e := Nat.pow_pos (by decide)
  have hN : U.h≤N := (size e U.h 1 θ elo ehi θp θhi step U.pos U.high (by decide)
    (by have p : 0<(internalWidth N e)^2 := Nat.pow_pos Vp;omega)).1
  exact sharp e q θ U o elo ehi θp θhi step qp qhi hN

private theorem compare {x y b η : ℝ} (e0 : 0≤η) (b0 : 0≤b) (b2 : b≤2) (h : |x-y|≤η*y) :
    (x-b)^2≤16*η^2+(2+4*η^2)*(y-b)^2 := by
  have u := pow_le_pow_left₀ (abs_nonneg (x-y)) h 2
  rw [sq_abs,mul_pow] at u
  have v : (x-b)^2≤2*(x-y)^2+2*(y-b)^2 := by nlinarith only [sq_nonneg ((x-y)-(y-b))]
  have w : y^2≤2*(y-b)^2+8 := by
    have t := pow_le_pow_left₀ b0 b2 2
    nlinarith only [sq_nonneg ((y-b)-b),t]
  have m := mul_le_mul_of_nonneg_left w (sq_nonneg η)
  nlinarith only [u,v,m,e0]

theorem paid (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω ε : ℝ) (ω0 : 0<ω) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(e q : ℕ) (θ : ℝ) (o : Mode e (next N e θ) ω ω0),
      baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
      (pr : q.Prime) → 2^baseBits N≤q → q≤2^e → 0<ShortScorePhysicalWidth.sigma N →
      letI : Fact q.Prime := ⟨pr⟩
      let a:=scale (q:=q) o.ask
      0<a ∧ FifthChildRationalGrid.markedMean q (M N)
        (fun Q r s=>(siteSum o.ask Q r s/a-primeBias (M N) Q)^2)≤ε := by
  let η := min 1 (ε/64)
  have ηp : 0<η := lt_min zero_lt_one (div_pos ep (by norm_num))
  have ηsq : η^2≤η := by rw [pow_two];exact mul_le_of_le_one_right ηp.le (min_le_left _ _)
  have small : 16*η^2≤ε/4 := by linarith only [ηsq,min_le_right 1 (ε/64)]
  have factor : 2+4*η^2≤6 := by linarith only [ηsq,(min_le_left 1 (ε/64) : η≤1)]
  have δp : 0<(1/(K ω)^2) := div_pos zero_lt_one (sq_pos_of_pos (Kpos ω))
  filter_upwards [PrintedMainReferenceBudget.all rh grh ω ω0,weightedNear rh grh ω η ω0 ηp,
    PrintedMainWeightedProjection.paid rh grh (1/(K ω)^2) (ε/12) δp (div_pos ep (by norm_num)),
    FifthIncomingPooledBudget.parentDenominatorLower rh] with N budget near rational many
  intro e q θ o elo ehi θp θhi step pr qlo qhi sp a
  letI : Fact q.Prime := ⟨pr⟩
  let V := internalWidth N e
  let P := childBox q (y N) (M N) V
  let w := weight N e q θ o.ask
  let wn := normalized (q:=q) ω o.ask
  let d := K ω*anchor (q:=q) o.ask
  obtain ⟨cp,ap,_,bounds⟩:=budget e q θ o elo ehi θp θhi step pr qlo qhi sp
  obtain ⟨_,proj⟩:=rational e q elo ehi pr qlo qhi wn bounds
  have dp : 0<d := mul_pos (Kpos ω) cp
  let U:=childNumerators q (y N) (M N) V
  let B:=childDenominatorsAt q V
  let an:=NativeWeightedPooledCentre.scale q (M N) U B wn
  have aEq : a=d*an := PrintedMainWeightScale.determinantScale q (M N) U B w d dp.ne'
  have Z (Q r : ℕ) (s : ZMod q) : weighted (P Q r s) w/a=weighted (P Q r s) wn/an := by
    rw [aEq,show weighted (P Q r s) w=d*weighted (P Q r s) wn from
      PrintedMainWeightScale.countScale (P Q r s) w d dp.ne',mul_div_mul_left _ _ dp.ne']
  have per (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N)) (s : ZMod q)
      (_hs : admissible q Q r s) :
      (siteSum o.ask Q r s/a-primeBias (M N) Q)^2≤
        16*η^2+(2+4*η^2)*(weighted (P Q r s) wn/an-primeBias (M N) Q)^2 := by
    have wd := near e q θ o elo ehi θp θhi step pr.pos qhi Q hQ r hr s
    have bd := LateAuxiliaryWeightedProjection.biasCap many.1 hQ
    have E : |siteSum o.ask Q r s/a-weighted (P Q r s) w/a|≤η*(weighted (P Q r s) w/a) := by
      rw [←sub_div,abs_div,abs_of_pos ap,←mul_div_assoc]
      exact div_le_div_of_nonneg_right wd ap.le
    rw [Z] at E
    exact compare ηp.le bd.1 bd.2 E
  have bnd := FifthChildRationalGrid.markedMono q (M N) _ _ per
  let T := fun Q r (s : ZMod q)=>(weighted (P Q r s) wn/an-primeBias (M N) Q)^2
  change _ ≤ FifthChildRationalGrid.markedMean q (M N) (fun Q r s=>16*η^2+(2+4*η^2)*T Q r s) at bnd
  rw [FifthChildRationalGrid.markedAdd,FifthChildRationalGrid.markedScale q (M N) (2+4*η^2) T] at bnd
  refine ⟨ap,bnd.trans ?_⟩
  have big := FifthChildRationalGrid.markedConst q (M N) many.2.2.1
    (mul_nonneg (by norm_num : (0:ℝ)≤16) (sq_nonneg η))
  change FifthChildRationalGrid.markedMean q (M N) T≤ε/12 at proj
  have other := mul_le_mul_of_nonneg_left proj (show 0≤2+4*η^2 by positivity)
  have paid := mul_le_mul_of_nonneg_right factor (div_nonneg ep.le (by norm_num : (0:ℝ)≤12))
  linarith only [big,other,paid,small,ep]

end PrintedMainPhysicalCentre
#print axioms PrintedMainPhysicalCentre.weightedNear
#print axioms PrintedMainPhysicalCentre.paid
