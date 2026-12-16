module

public import PhysicalReferenceEnergy
public import MainRoutedOwnTail
import all MainRoutedOwnTail

@[expose] public section

/-! Astra 6.2. Vanishing relative squared deviation from the actual sum of point references. -/
noncomputable section
namespace PhysicalEarlyReferenceEnergy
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

theorem onGood (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ) (win : Fin 5) (p Q r : ℕ),
    n+2=mainDegree N → win.val<3 → Tagged N win p →
    (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
    Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    ¬FifthOwnRationalPopulation.bad (ShortDescent.angleBins N)
      (FifthOwnRationalPopulation.rationalCutoff N) (fieldHeight N) (sourceWidth N win) p Q r →
    ∀ A : FixedBase N n Q r,
    let σ := ShortScorePhysicalWidth.sigma N
    let S := MainRoutedRaw.rationalPoints N win p Q r
    let d := fun v => MainRoutedOwnNative.density N win Q r v
    let D₀ := ∑v∈S,d v
    let θ:=(D N)^(-(1/4:ℝ))
    let C:=MainRoutedOwnCenter.cap N
    let η:=MainRoutedOwnTail.price N
    0<D₀ ∧ DyadicCoefficientDraw.tape σ N.size (n+2)
      (fun xs=>(((MainRoutedRaw.ordinaryPoints N n win p Q r A.form xs).card:ℝ)-D₀)^2)≤
        (4*θ^2+4*(C+1)*η+7*η)*D₀^2 := by
  filter_upwards [nativeMoment rh grh,MainRoutedOwnNative.trueScalarMean rh grh,
    MainRoutedOwnCenter.point rh grh,MainRoutedOwnPoint.badProbability,prices,FifthOwnSeparated.coefficientPrices,
    IntegerInputScales.geometry]
    with N moment means point faults reserves coeff geo
  intro n win p Q r degree early tag rough hQ hr good A σ S d D₀ θ C η
  let Z := MainRoutedOwnCount.count N n win p Q r A.form
  let U := MainRoutedOwnCenter.proxy N n win Q r A.form
  let R := MainRoutedOwnPair.residual N n win Q r A.form
  let B := MainRoutedOwnCenter.bad N n Q r A.form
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
  have nonnegative a : 0≤W a := mul_nonneg (by linarith only [C0]) (sum_nonneg fun v hv =>
    mul_nonneg (dpos _ hv).le (by split <;> norm_num))
  have th0 : 0≤θ:=rpow_nonneg (zero_le_one.trans geo.1) _
  have center a : |(∑v∈S,U v a)-D₀|≤θ*D₀+W a := by
    apply PhysicalReferenceEnergy.centered S (fun v=>U v a) d (fun v=> B v a) C θ C0 th0 (fun v hv=>(dpos v hv).le)
    intro v hv
    exact (estimates v hv a).2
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
  have capW (x) : W x≤(C+1)*D₀:=by
    apply mul_le_mul_of_nonneg_left _ (by linarith only [C0])
    apply sum_le_sum
    intro v hv
    by_cases h : B v x <;> simp [h,(dpos v hv).le]
  have dim : n+2≤N.size := by rw [degree]; exact (by omega : mainDegree N≤8*mainDegree N).trans coeff.2.1
  have full:=PhysicalReferenceEnergy.full coeff.1 sp dim D₀ C θ η Dp.le C0 Z
    (fun a=>∑v∈S,U v a) (fun a=>∑v∈S,R v a) W decomp nonnegative capW center MS exc reserves.2.2.2.1
  refine ⟨Dp,le_trans (le_of_eq ?_) full⟩
  apply congrArg (DyadicCoefficientDraw.tape σ N.size (n+2))
  funext xs
  dsimp only [Z]
  rw [MainRoutedOwnCount.countTape]

end PhysicalEarlyReferenceEnergy
#print axioms PhysicalEarlyReferenceEnergy.onGood
