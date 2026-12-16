module

public import MainRoutedOwnScalar
public import Mathlib.Data.Nat.Size
public import MainRoutedRaw
public import MainRoutedMarked
public import OriginalMainScalarBad
public import OriginalMainScalarTypical

@[expose] public section

/-! Astra 6.2. The unmarked scalar exceptional event at an actual
point in each of the first three main rational-source routes. -/
noncomputable section
namespace MainRoutedOwnPoint
open Filter Real Finset FifthWindowCase FifthIncoming IntegerInputScales
open MainRoutedSchedule MainInternalRational MainInternalPhysicalEndpoint
open OriginalMainLocalCount
open FifthOwnRationalPopulation (fieldHeight physical rootScale)
open GaussianFibres ScalarConditioned
open scoped Classical Topology

set_option maxRecDepth 12000
set_option maxHeartbeats 4800000

def step (Q r : ℕ) (v : ℕ × ℕ) : ℕ :=
  (FifthSourceIdealPair.multiplier Q r v).natAbs

def radius (N Q r : ℕ) (v : ℕ × ℕ) : ℝ :=
  ShortScorePhysicalWidth.outer N 1 (step Q r v) v.2 ((v.1 : ℝ) / v.2)

def rate (N : ℕ) : ℝ :=
  52 * exp (-OriginalMainScalarBad.rate N) + 4 * exp (-((N.size : ℝ)^10))

theorem badProbability :
    ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (win : Fin 5) (p Q r : ℕ),
    n+2=mainDegree N → win.val<3 → Tagged N win p →
    (hQ : Q∈fieldPrimes (fieldHeight N)) → (hr : r∈offsets (fieldHeight N)) →
    ∀ (A : FixedBase N n Q r) (v : ℕ×ℕ), v∈MainRoutedRaw.rationalPoints N win p Q r →
    FifthOwnFieldCount.probabilityWithExhaustion (ShortScorePhysicalWidth.sigma N) N.size (n+2)
      (fun a => OriginalMainScalarTypical.bad N (step Q r v) (radius N Q r v)
        (FifthOwnFieldCount.fieldValue n Q r A.form v a)) ≤ rate N := by
  filter_upwards [MainRoutedMarked.nonzeroRoute, OriginalMainScalarBad.width, OnePointAtInput.badMass,
    FifthBaseCenter.centerAt, FifthChildAlgebra.actualRanges, FifthOwnSeparated.coefficientPrices,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000, IntegerInputScales.powers 12,
    geometry, IntegerInputScales.schedule 2, eventually_gt_atTop (0:ℕ)]
    with N routes setup model centers ranges coeff big powers geo sched np
  intro n win p Q r degree early tag hQ hr A v hv
  let e := levelBits N (route win)
  let V := internalWidth N e
  let σ := ShortScorePhysicalWidth.sigma N
  let h := step Q r v
  let X := radius N Q r v
  let T := X / (8*(N.size:ℝ)^11)
  let cut := OriginalMainProxyRadial.threshold N X
  let R₀ := 4*(N.size:ℝ)^11
  obtain ⟨elo,ehi,enext,_⟩ := routes win early
  obtain ⟨_,ab,prim,_,bv,k,hk,eq⟩ :=
    physical (y:=FifthOwnRationalPopulation.rationalCutoff N) (V:=V) tag.1.pos hQ hr hv
  have vb : 0<v.2 := (Nat.zero_le _).trans_lt ab
  have bU : v.2≤V := denominatorLe bv
  have bL : (V:ℝ)/2≤v.2 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have lin := (denominatorData bv).2.1
    have bound : V≤v.2*2 := by omega
    exact_mod_cast bound
  obtain ⟨kp,klo,khi,_,_⟩ := tagData (q:=1) tag.1.pos hk
  have eqI : (Q:ℤ)*v.1+((p*k:ℕ):ℤ)=(r:ℤ)*v.2 := by exact_mod_cast eq
  have mulEq : FifthSourceIdealPair.multiplier Q r v= -2*((p*k:ℕ):ℤ) := by
    unfold FifthSourceIdealPair.multiplier
    linarith only [eqI]
  have hEq : h=2*(p*k) := by
    dsimp only [h,step]
    rw [mulEq, Int.natAbs_mul]
    rfl
  have hp : 0<h := by rw [hEq]; exact Nat.mul_pos (by decide) (Nat.mul_pos tag.1.pos kp)
  have hV : h≤fieldHeight N*V := by rw [hEq]; omega
  have baseStep : fieldHeight N*v.2≤8*h := by
    rw [hEq]
    have leV := Nat.mul_le_mul_left (fieldHeight N) bU
    omega
  have hn : FifthSourceIdealPair.multiplier Q r v≠0 := Int.natAbs_pos.mp hp
  let R := MainRoutedOwnScalar.unmarked (FieldIncidences.evaluation A.form v)
    (FifthSourceIdealPair.multiplier Q r v) hn
  let scale := FifthSourceIdealPair.scalarWidth n v (σ:ℝ)
  let t := (v.1:ℝ)/v.2
  have t0 : 0≤t := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have t1 : t≤1 := (div_le_one (Nat.cast_pos.mpr vb)).mpr (Nat.cast_le.mpr ab.le)
  have qU : (1:ℕ)≤2^e := Nat.pow_pos (by decide)
  obtain ⟨_Tp,Xp,Th,grid,trim⟩ := setup e 1 h v.2 (61/50) t elo ehi
    (by norm_num) (by norm_num) enext (by decide) qU hp hV bL bU t0 t1
  have Jp : 0<(N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2000).trans_le big)
  have j1 : (1:ℝ)≤N.size := by exact_mod_cast (show 1≤N.size by omega)
  have cut0 : 0≤cut := mul_nonneg (mul_nonneg (by norm_num) Xp.le) (exp_pos _).le
  have Tc : PhysicalScalarException.width R scale=T := by
    dsimp only [PhysicalScalarException.width,scale,FifthSourceIdealPair.scalarWidth,T,
      radius,X,t,ShortScorePhysicalWidth.outer,MainRoutedOwnScalar.unmarked,R]
    rw [←Int.cast_abs,←Nat.cast_natAbs]
    simp only [Nat.cast_one, Int.cast_one, div_one]
    rw [←degree,show n+2-1=n+1 by omega]
    change (σ:ℝ)*((v.2:ℝ)^(n+1)*‖EvaluationPlane.row (n+2) ((v.1:ℝ)/v.2)‖)*(h:ℝ)=
      (8*(N.size:ℝ)^11*(σ:ℝ)*(h:ℝ)*(v.2:ℝ)^(n+1)*
        ‖EvaluationPlane.row (n+2) ((v.1:ℝ)/v.2)‖)/(8*(N.size:ℝ)^11)
    field_simp [Jp.ne']
  have cent : |(R.F:ℝ)/(R.q:ℝ)|≤X/2 := by
    have Hq : 3*ShortScorePhysicalWidth.fieldM N<4*Q := by
      have h₁ := (fieldPrimeData hQ).2.1
      change 3*fieldHeight N<4*Q
      omega
    have H := centers Q r v.1 v.2 1 h A.c A.b (fieldPrimeData hQ).1.pos
      Hq (fieldPrimeData hQ).2.2 (offsetLt hQ hr).le (by decide) vb ab.le baseStep
      A.anchor A.digits A.bits
    simpa only [MainRoutedOwnScalar.unmarked,R,FixedBase.form,FifthSourcePairCase.evaluate,
      degree,Nat.cast_one,Int.cast_one,radius,X,t,h] using H
  have cover : |(R.F:ℝ)/(R.q:ℝ)|+R₀*T≤X := by
    have eq₀ : R₀*T=X/2 := by dsimp only [R₀,T]; field_simp [Jp.ne'] <;> ring
    linarith only [cent,eq₀]
  have jL : (L N)^12≤N.size := by
    have la := zero_lt_one.trans_le geo.2.1
    have bound := log_le_log (Nat.cast_pos.mpr np) (Nat.cast_le.mpr (Nat.lt_size_self N).le)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at bound
    have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have ln : log (N:ℝ)≤(N.size:ℝ) := bound.trans (by nlinarith only [lg,Jp.le])
    have da : rootScale N≤D N := by
      change (D N)^(1/3:ℝ)≤D N
      nth_rw 2 [←rpow_one (D N)]
      exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    have dJ : D N≤N.size := (div_le_iff₀ la).mpr
      (ln.trans (le_mul_of_one_le_right Jp.le geo.2.1))
    exact powers.trans (da.trans dJ)
  have rad : OriginalMainScalarBad.rate N≤Real.pi*R₀^2/2 := by
    have l := jL.trans (le_self_pow₀ j1 (by decide : (22:ℕ)≠0))
    have pi1 : 1≤Real.pi := by linarith only [Real.pi_gt_three]
    have piU := mul_le_mul_of_nonneg_right pi1 (pow_nonneg Jp.le 22)
    have id : R₀^2=16*(N.size:ℝ)^22 := by dsimp only [R₀]; rw [mul_pow,←pow_mul]; norm_num
    rw [id]
    have L0 : 0≤(L N)^12 := pow_nonneg (by linarith only [sched.2.1]) _
    dsimp only [OriginalMainScalarBad.rate]
    linarith only [l,piU,L0]
  have Vb : v.2≤parentV N := bU.trans ((widthRange elo ehi).2.trans ranges.widthHigh)
  have small : n+2≤N.size := by rw [degree]; exact (by omega : mainDegree N≤8*mainDegree N).trans coeff.2.1
  have jr : 2000≤(N.size:ℝ) := Nat.cast_le.mpr big
  have sp : 0<σ := coeff.2.2.1
  obtain ⟨s2,sg⟩ := OriginalMainScalarBad.smoothing jr small (Nat.cast_nonneg v.1)
    (Nat.cast_le.mpr ab.le) (Nat.cast_pos.mpr vb) (FifthOwnProxyLaw.sigmaBound Vb jr)
  obtain ⟨u,w,bez⟩ := prim.isCoprime
  have raw := model R n (v.1:ℤ) (v.2:ℤ) u w σ R₀ cut X (Int.natCast_pos.mpr vb)
    bez (Nat.one_le_cast.mpr sp) (by positivity) cut0
  simp only [Int.cast_natCast] at raw
  change _ → _ → 2≤PhysicalScalarException.width R scale/(h:ℝ) →
    exp (4*(L N)^16)*(h:ℝ)≤PhysicalScalarException.width R scale →
    cut/PhysicalScalarException.width R scale≤exp (-((L N)^16/2)) → _ →
    |(R.F:ℝ)/(R.q:ℝ)|+R₀*PhysicalScalarException.width R scale≤X → _ at raw
  rw [Tc] at raw
  have ideal := (le_abs_self _).trans (raw s2 sg Th grid trim rad cover)
  rw [show R.allowed=Set.univ from MainRoutedOwnScalar.allLabels _ _ _,
    show R.h.natAbs=h from rfl] at ideal
  simp only [FibreWeights.conditioned,FibreWeights.mean, Set.indicator_univ, mul_one] at ideal
  let event := fun (a : Fin (n+2)→ℤ) => OriginalMainScalarTypical.bad N h X
    (FifthOwnFieldCount.fieldValue n Q r A.form v a)
  let f := fun a => if event a then (1:ℝ) else 0
  have eqF (a : Fin (n+2)→ℤ) :
      PhysicalScalarException.test h (IntegerPhaseDenominator.z N) (RoundedScoreCutoffs.down ((L N)^16)) cut X
        (R.divide (ScalarCoefficientPlane.target n v.1 v.2 a)) = f a := by
    change PhysicalScalarException.test h (IntegerPhaseDenominator.z N)
      (OriginalScalarScoreTypical.smallScore N) (OriginalMainProxyRadial.threshold N X) X _ = _
    rw [←OriginalMainScalarBad.observation,
      show (R.divide (ScalarCoefficientPlane.target n v.1 v.2 a)).natAbs=_
        from MainRoutedOwnScalar.tapeObservation n Q r A.form v hn a]
    unfold OriginalMainScalarBad.test PhysicalScalarException.test
    dsimp only [f,event]
    refine if_congr ?_ rfl rfl
    simp only [PhysicalScalarException.event, OriginalMainScalarTypical.bad, Int.natAbs_natCast,
      Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ)≤(FifthOwnFieldCount.fieldValue n Q r A.form v a:ℝ))]
  simp_rw [eqF] at ideal
  have jf : 64≤N.size := by omega
  have df := (abs_le.mp (DyadicSearchLaw.originalSigned N.size σ (n+2) jf sp small f
    (fun a => by dsimp only [f]; split <;> norm_num))).2
  change FifthOwnFieldCount.finiteMean σ N.size (n+2) f-FibreWeights.mean (CoefficientLaw.raw σ) f≤_ at df
  have exhaust := FifthOwnFieldCount.exhaustionBound σ N.size (n+2) jf sp small
  rw [FifthOwnFieldCount.probabilityWithExhaustionEq]
  change FifthOwnFieldCount.finiteMean σ N.size (n+2) f+1-
    FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun _ => 1)≤rate N
  change FibreWeights.mean (CoefficientLaw.raw σ) f≤52*exp (-OriginalMainScalarBad.rate N) at ideal
  unfold rate
  linarith only [df,exhaust,ideal]

end MainRoutedOwnPoint
#print axioms MainRoutedOwnPoint.badProbability
