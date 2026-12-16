module

public import MainRoutedOwnTail
public import Batteries.Tactic.OpenPrivate
import all MainRoutedOwnTail

@[expose] public section

/-! Astra 6.2. The actual second moment on a populated earlier source fibre. -/
noncomputable section
namespace MainEarlyOriginalEnergy
open MainRoutedOwnTail
open private nativeMoment prices centeredSum weightedBadMean from MainRoutedOwnTail
open Filter Real Finset FifthWindowCase FifthIncoming IntegerInputScales
open MainRoutedSchedule hiding radius
open MainRoutedOwnPoint MainRoutedOwnNative MainRoutedOwnPair MainRoutedOwnCenter
open OriginalMainLocalCount FifthOwnFieldCount MainRoutedOwnCount
open FifthOwnRationalPopulation (fieldHeight workScale scaleTop)
open scoped Classical Topology BigOperators

set_option maxRecDepth 14000
set_option maxHeartbeats 17000000

private theorem perBound {V Y W S C : ℝ} (v0 : 0≤V) (vu : V≤2*S+W)
    (w0 : 0≤W) (wu : W≤(C+1)*S) :
    (V+Y)^2≤16*S^2+4*((C+1)*S)*W+2*Y^2 := by
  have w2:=(mul_le_mul_of_nonneg_right wu w0)
  nlinarith only [pow_le_pow_left₀ v0 vu 2,sq_nonneg (2*S-W),sq_nonneg (V-Y),w2]

private theorem payBound {z u w y S C η : ℝ}
    (total : z≤u+4*((C+1)*S)*w+2*y) (cons : u≤16*S^2)
    (mW : w≤η*S) (mY : y≤3*η*S^2) (c0 : 0≤C) (sp : 0≤S)
    (cη : C*η≤1) (small : η≤1) (tiny : 3*η≤1/512) : z≤26*S^2 := by
  have ws:=mul_le_mul_of_nonneg_left mW (show 0≤4*((C+1)*S) by positivity)
  have cx:=mul_le_mul_of_nonneg_right cη (sq_nonneg S)
  have ex:=mul_le_mul_of_nonneg_right small (sq_nonneg S)
  have ex3:=mul_le_mul_of_nonneg_right tiny (sq_nonneg S)
  nlinarith only [total,cons,ws,cx,ex,mY,ex3,sq_nonneg S]

private theorem completedSquare {d : ℕ} (f : (Fin d→ℤ)→ℝ) (xs) :
    DyadicSearchLaw.completed (fun x=>(f x)^2) xs=(DyadicSearchLaw.completed f xs)^2 := by
  unfold DyadicSearchLaw.completed
  by_cases h : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs)
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,zero_pow (by decide : (2:ℕ)≠0)]

theorem onGoodSquare (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ) (win : Fin 5) (p Q r : ℕ),
    n+2=mainDegree N → win.val<3 → Tagged N win p →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ¬FifthOwnRationalPopulation.bad (ShortDescent.angleBins N)
      (FifthOwnRationalPopulation.rationalCutoff N) (fieldHeight N) (sourceWidth N win) p Q r →
    ∀ A : FixedBase N n Q r,
    let σ := ShortScorePhysicalWidth.sigma N
    let μ := MainRoutedRaw.μ N n win p Q r A.form
    let S := MainRoutedRaw.rationalPoints N win p Q r
    let d := fun v => MainRoutedOwnNative.density N win Q r v
    let D₀ := ∑v∈S,d v
    0<D₀ ∧ (7/8)*D₀≤μ ∧
    DyadicCoefficientDraw.tape σ N.size (n+2)
      (fun xs=>((MainRoutedRaw.ordinaryPoints N n win p Q r A.form xs).card:ℝ)^2)≤26*D₀^2 := by
  filter_upwards [nativeMoment rh grh,MainRoutedOwnNative.trueScalarMean rh grh,
    MainRoutedOwnCenter.point rh grh,MainRoutedOwnPoint.badProbability,prices,FifthOwnSeparated.coefficientPrices,
    IntegerInputScales.geometry,((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp Dtop).eventually_ge_atTop 64,OriginalWeightedExcess.reserveTop.eventually_ge_atTop 17002,MainRoutedOwnTail.onGood rh grh]
    with N moment means point faults reserves coeff geo small fat earlyTail
  intro n win p Q r degree early tag rough hQ hr good A σ μ S d D₀
  let Z := MainRoutedOwnCount.count N n win p Q r A.form
  let U := MainRoutedOwnCenter.proxy N n win Q r A.form
  let R := MainRoutedOwnPair.residual N n win Q r A.form
  let B := MainRoutedOwnCenter.bad N n Q r A.form
  let C := MainRoutedOwnCenter.cap N
  let η := price N
  let W := fun a => (C+1)* ∑v∈S,d v*(if B v a then (1:ℝ) else 0)
  let E := finiteMean σ N.size (n+2)
  have sp : 0<σ := coeff.2.2.1
  have jp : 0<N.size := (by decide : 0<64).trans_le coeff.1

  have dpos (v) (hv : v∈S) : 0<d v := (exp_pos _).trans_le
    (means n win p Q r degree early tag rough hQ hr A v hv).1
  have summary := moment n win p Q r degree early tag rough hQ hr good A
  have Dp : 0<D₀ := summary.1
  have MS : E (fun a => (∑v∈S,R v a)^2)≤3*η*D₀^2 := summary.2
  have C0 : 0≤C := rpow_nonneg (zero_le_one.trans geo.1) _
  have estimates (v : ℕ×ℕ) (hv : v∈S) (a : Fin (n+2)→ℤ) := point n win p Q r early tag hQ hr A.form v hv a
  have ε : (D N)^(-(1/4:ℝ))≤1/64 := by
    rw [rpow_neg (zero_le_one.trans geo.1),←one_div]
    exact one_div_le_one_div_of_le (by norm_num) small
  have nonnegative a : 0≤W a := mul_nonneg (by linarith only [C0]) (sum_nonneg fun v hv =>
    mul_nonneg (dpos _ hv).le (by split <;> norm_num))
  have center a : |(∑v∈S,U v a)-D₀|≤D₀/64+W a := by
    apply centeredSum S (fun v => U v a) d (fun v => B v a) C C0 (fun v hv => (dpos v hv).le)
    intro v hv
    obtain ⟨_,u0,u1,typ⟩ := estimates v hv a
    refine ⟨u0,u1,fun good => (typ good).trans ?_⟩
    exact (mul_le_mul_of_nonneg_right ε (dpos v hv).le).trans_eq (by ring)
  have badAt (v) (hv : v ∈ S) : probabilityWithExhaustion σ N.size (n+2) (B v) ≤ rate N := by
    dsimp only [σ,B,MainRoutedOwnCenter.bad]
    exact faults n win p Q r degree early tag hQ hr A v hv
  have exc : E W≤η*D₀ := by
    have first := weightedBadMean sp jp S d B C (rate N) (by linarith only [C0])
      (fun v hv => (dpos v hv).le) badAt
    exact first.trans (mul_le_mul_of_nonneg_right reserves.2.2.1 Dp.le)
  have decomp (a) : Z a=(∑v∈S,U v a)+(∑v∈S,R v a) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro v _
    dsimp only [U,MainRoutedOwnCenter.proxy]
    ring
  have smallη : η≤1:=reserves.2.2.2.2.2.1.trans (by norm_num)
  have Cη : C*η≤1:=by
    change (D N)^(17000:ℝ)*(D N)^(-7*IntegerInputScales.B N)≤1
    rw [←rpow_add (zero_lt_one.trans_le geo.1)]
    exact rpow_le_one_of_one_le_of_nonpos geo.1 (by linarith only [fat])
  have per (x : Fin (n+2)→ℤ) : (Z x)^2≤
      16*D₀^2+4*((C+1)*D₀)*(W x)+2*(∑v∈S,R v x)^2:=by
    let V:=∑v∈S,U v x
    have vz : 0≤V:=sum_nonneg (fun v hv=>(estimates v hv x).2.1)
    have vu : V≤2*D₀+W x:=by linarith only [(abs_le.mp (center x)).2,Dp]
    have wu : W x≤(C+1)*D₀:=by
      apply mul_le_mul_of_nonneg_left _ (by linarith only [C0])
      apply sum_le_sum
      intro v hv
      by_cases h : B v x <;> simp [h,(dpos v hv).le]
    rw [decomp]
    exact perBound vz vu (nonnegative x) wu
  have integrated:=meanMono sp jp _ _ per
  rw [meanAdd,meanAdd,meanScale σ N.size (n+2) (4*((C+1)*D₀)) W,
      meanScale σ N.size (n+2) 2 (fun a=>(∑v∈S,R v a)^2)] at integrated
  have one:=completionLeOne (d:=n+2) sp jp
  have cons : finiteMean σ N.size (n+2) (fun _=>16*D₀^2)≤16*D₀^2:=by
    rw [show (fun _ : Fin (n+2)→ℤ=>16*D₀^2)=(fun _=> (16*D₀^2)*1) by funext;ring,meanScale]
    exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (sq_nonneg _)) one
  have zz : E (fun a=>(Z a)^2)≤26*D₀^2:=
    payBound integrated cons exc MS C0 Dp.le Cη smallη reserves.2.2.2.2.1
  have tape : E (fun a=>(Z a)^2)=DyadicCoefficientDraw.tape σ N.size (n+2)
      (fun xs=>((MainRoutedRaw.ordinaryPoints N n win p Q r A.form xs).card:ℝ)^2):=by
    apply congrArg (DyadicCoefficientDraw.tape σ N.size (n+2))
    funext xs
    rw [completedSquare];exact congrArg (fun t : ℝ=>t^2) (MainRoutedOwnCount.countTape N n win p Q r A.form xs)
  exact ⟨Dp,(earlyTail n win p Q r degree early tag rough hQ hr good A).1,tape ▸ zz⟩
end MainEarlyOriginalEnergy
#print axioms MainEarlyOriginalEnergy.onGoodSquare
