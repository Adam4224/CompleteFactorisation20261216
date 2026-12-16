module

public import NativeLateMainFixedTag
public import FifthOwnThinGrid

@[expose] public section

/-! Astra 6.2. Original unmarked counts and close pairs for each fixed
tag, including every rational environment. -/
noncomputable section
namespace NativeLateMainFixedPopulation

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthOwnRationalPopulation
open NativeLateMainFixedTag (rationalPoints relativeResidual)
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule (sourceWidth)
open MainRoutedSchedule (Tagged)
open PhysicalSourceRationalCentre (scale)
open scoped Classical BigOperators Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 7900000

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀i p,Tagged N i p →
    let V:=sourceWidth k N i
    let m:=reference (y N) (M N) V p
    let C:=fun Q r=>(rationalPoints k N i p Q r).card
    let T:=fun Q r=>(FifthChildSlopeGrid.pairSet (mesh N) (rationalPoints k N i p Q r)).card
    0<m ∧ originalMean (M N) (fun Q r=>(C Q r:ℝ)^2)≤10*m^2 ∧
      originalMean (M N) (fun Q r=>(C Q r:ℝ))≤6*m ∧
      originalMean (M N) (fun Q r=>(T Q r:ℝ))≤26*(262144^2+1)*m^2/(mesh N:ℝ) := by
  filter_upwards [NativeLateMainOwn.originalPopulation late rh,relativeResidual late rh,
    OriginalWeightedExcess.meshPrices 0 0 1 (by norm_num) (by norm_num) (by norm_num),scaleTop.eventually_ge_atTop 24000,
    timeTop.eventually_ge_atTop 1,FifthIncomingPooledBudget.parentDenominatorLower rh]
    with N pop rel meshp work time env
  intro i p tag V m C T
  let A:=paidError (y N) (M N) V p
  let J:=mesh N
  let t:=exp (-workScale N/12000)
  have jp : 0<J := Nat.ceil_pos.mpr (exp_pos _)
  have j0 : 0<(J:ℝ):=Nat.cast_pos.mpr jp
  have Hj : 0<H N:=by linarith only [time]
  have W := mul_le_mul_of_nonneg_right work Hj.le
  change 24000*H N≤workScale N at W
  have t1 : t≤1:=exp_le_one_iff.mpr (by linarith only [W,Hj])
  obtain ⟨mp,_,_,square,_,cell⟩ := pop i p tag
  change 0 < m at mp
  have small : A≤t*m^2 := (div_le_iff₀ (sq_pos_of_pos mp)).mp (rel i p tag)
  have jb : (J:ℝ)≤exp (H N):=by
    have e : (J:ℝ)*exp (-H N)≤1:=by
      change (OriginalWeightedExcess.squareMesh N:ℝ)*exp (-H N)≤1
      simpa only [zero_mul,add_zero,neg_zero,rpow_zero,neg_mul,one_mul] using meshp.2.2
    rwa [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at e
  have Jt : (J:ℝ)^2*t≤1 := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg J) jb 2) (exp_pos _).le).trans
    rw [←exp_nat_mul,←exp_add,exp_le_one_iff]
    simp only [Nat.cast_ofNat,t]
    linarith only [W]
  have little : A≤m^2/(J:ℝ)^2 := by
    apply small.trans
    exact ((mul_le_mul_of_nonneg_right ((le_div_iff₀ (sq_pos_of_pos j0)).mpr
      (by simpa only [mul_comm] using Jt)) (sq_nonneg m)).trans_eq (by ring))
  have sq : originalMean (M N) (fun Q r=>(C Q r:ℝ)^2)≤10*m^2 := by
    have s := mul_le_mul_of_nonneg_right t1 (sq_nonneg m)
    change originalMean (M N) (fun Q r=>(C Q r:ℝ)^2)≤8*m^2+2*A at square
    linarith only [square,s,small]
  have envp:=env.2.2.1
  have firstBound := originalMono (M N) (fun Q r=>(C Q r:ℝ))
    (fun Q r=>m+((C Q r:ℝ)^2)/(2*m)) (fun Q _ r _=>by
      apply (mul_le_mul_iff_right₀ (show 0<2*m by positivity)).mp
      have e : (2*m)*(m+(C Q r:ℝ)^2/(2*m))=2*m^2+(C Q r:ℝ)^2 := by
        rw [mul_add, mul_div_cancel₀ _ (by positivity : 2*m ≠ 0)]
        ring
      rw [e]
      nlinarith only [sq_nonneg ((C Q r:ℝ)-m),sq_nonneg m])
  rw [show (fun Q r=>m+((C Q r:ℝ)^2)/(2*m))=(fun Q r=>m+(1/(2*m))*((C Q r:ℝ)^2)) by funext;ring,
    FifthOwnRationalPopulation.meanAdd,FifthOwnRationalPopulation.meanConst _ envp,originalScale] at firstBound
  have m6 : originalMean (M N) (fun Q r=>(C Q r:ℝ))≤6*m := firstBound.trans
    ((add_le_add_right (mul_le_mul_of_nonneg_left sq (by positivity : 0≤1/(2*m))) m).trans_eq
      (by field_simp [mp.ne'];ring))
  have close := FifthOwnThinGrid.onOriginal (N:=N) (y:=y N) (M:=M N) (p:=p) tag.1.pos (Nat.pow_pos (by decide) : 0<V) jp _ cell
  have same (Q r : ℕ) :
      FifthOwnFieldCount.closePairs N (rationalPoints k N i p Q r)=
        FifthChildSlopeGrid.pairSet (mesh N) (rationalPoints k N i p Q r) := by
    unfold FifthOwnFieldCount.closePairs FifthChildSlopeGrid.pairSet
    apply Finset.filter_congr
    intro vw _
    rfl
  rw [←FifthChildRationalGrid.meshEq N] at close
  change originalMean (M N) (fun Q r=>(FifthOwnFieldCount.closePairs N (rationalPoints k N i p Q r)).card)≤
    13*(J:ℝ)*(2*262144^2*m^2/(J:ℝ)^2+2*A) at close
  simp_rw [same] at close
  refine ⟨mp,sq,m6,close.trans ?_⟩
  have e := mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left little (by norm_num : (0:ℝ)≤2)) (2*262144^2*m^2/(J:ℝ)^2))
    (mul_nonneg (by norm_num : (0:ℝ)≤13) j0.le)
  change _ ≤ 26*(262144^2+1)*m^2/(J:ℝ)
  exact e.trans_eq (by field_simp [j0.ne'] <;> ring)

end NativeLateMainFixedPopulation
