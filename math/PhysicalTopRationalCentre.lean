module

public import FifthTopObservables
public import PhysicalSourceRationalCentre
public import SamplingPrimeL1
import all FifthSourcePositiveRows

@[expose] public section

/-! Astra 6.2. The deterministic outer-density sum at the actual
top-window rational points agrees in square with its prime centre. -/
noncomputable section
namespace PhysicalTopPrimeLimit

open Filter Finset Real FifthWindowCase FifthIncoming FifthOwnRationalPopulation FifthOwnFieldCount
open FifthSourcePairCase FifthIncomingPublic MainRoutedSchedule IntegerInputScales
open PhysicalSourceRationalCentre FifthTopProxyOriginal
open private ownEndpoint from FifthSourcePositiveRows
open scoped Classical Topology BigOperators
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000

def common (N : ℕ) := FifthSourcePositiveRows.boxDensity N 1

def reference (N p : ℕ) : ℝ := actualReference N p*common N

theorem densitySpan (rh : RiemannHypothesis) (h : ℝ) (hp : 0<h) :
    ∀ᶠ N : ℕ in atTop,∀ n : ℕ,n+2=mainDegree N → ∀j : Fin 5,∀p Q r : ℕ,
    route j=0 → Tagged N j p → Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
    let C := ((MainRoutedRaw.rationalPoints N j p Q r).card:ℝ)
    let c := common N
    |siteMass N n j p Q r-C*c|≤h*(C*c) := by
  have h1 : 1<1+h := by linarith only [hp]
  have ηp := log_pos h1
  filter_upwards [FifthSourcePositiveRows.sourcePointDensityNear rh (log (1+h)) ηp,
    MainRoutedTopOwn.topGeometry] with N near geometry
  intro n dn j p Q r top tagged hQ hr C c
  have hEq : ShortScorePhysicalWidth.fieldM N=fieldHeight N := rfl
  rw [hEq] at near
  let y := rationalCutoff N
  let M := fieldHeight N
  let V := parentV N
  let S := ownPoints y M V p Q r
  have tag : p∈sourcePrimes (p-1) := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have pp:=tagged.1.two_le;omega,
    by have pp:=tagged.1.two_le;omega⟩,tagged.1⟩
  have points : MainRoutedRaw.rationalPoints N j p Q r=S := by
    rw [MainRoutedRaw.rationalPoints,(geometry j top).1]
    exact FifthOwnSource.samePoints tagged.1.pos
  have ranges (v : ℕ×ℕ) (hv : v∈S) : |density N n Q r v-c|≤h*c := by
    have low : c/(1+h)≤density N n Q r v ∧ density N n Q r v≤(1+h)*c := by
      with_reducible
        have pool := @ownMem y M V (p-1) p Q r tag v hv
        have pos := @FifthSourceUnit.stepPositive 1 y M V (p-1) Q r 0 v pool
        have vv : 1≤V := by dsimp only [V,parentV];exact Nat.one_le_pow _ _ (by decide)
        have est := near 1 (p-1) Q r y 0 Nat.one_pos vv hQ hr v pool
      dsimp only at est
      rw [ownEndpoint N n Q r v dn pos] at est
      rw [exp_neg,exp_log (zero_lt_one.trans h1),inv_mul_eq_div] at est
      exact est.2
    have c0 : 0≤c := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have q : 1-h≤1/(1+h) := (le_div_iff₀ (zero_lt_one.trans h1)).mpr (by nlinarith only [sq_nonneg h])
    have lower := mul_le_mul_of_nonneg_right q c0
    rw [abs_le]
    constructor
    · linarith only [lower,low.1,show (1/(1+h))*c=c/(1+h) by ring]
    · linarith only [low.2,show (1+h)*c=c+h*c by ring]
  have count : C=(S.card:ℝ) := by dsimp only [C];rw [points]
  have cr : ∑ _v∈S,c=C*c := by rw [sum_const,nsmul_eq_mul,count]
  have sr : siteMass N n j p Q r=∑v∈S,density N n Q r v := by
    rw [siteMass,points,referenceMass]
  rw [sr,←cr,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ranges).trans_eq (by rw [mul_sum]))

private theorem centerError {s C c m b h : ℝ} (cp : 0<c) (mp : 0<m)
    (span : |s-C*c|≤h*(C*c)) :
    (s/(m*c)-b)^2≤(2*h^2/m^2)*C^2+2*(C/m-b)^2 := by
  let x := (s-C*c)/(m*c)
  let y := C/m-b
  have eq : s/(m*c)-b=x+y := by dsimp only [x,y];field_simp [cp.ne',mp.ne'];ring
  have a := pow_le_pow_left₀ (abs_nonneg _) span 2
  rw [sq_abs] at a
  have res : x^2≤(2*h^2/m^2)*C^2/2 := by
    calc
      x^2 = (s-C*c)^2/(m*c)^2 := by simp only [x,div_pow]
      _ ≤ (h*(C*c))^2/(m*c)^2 := div_le_div_of_nonneg_right a (sq_nonneg _)
      _ = _ := by field_simp [cp.ne',mp.ne']
  rw [eq]
  change (x+y)^2≤(2*h^2/m^2)*C^2+2*y^2
  calc
    (x+y)^2≤2*x^2+2*y^2 := by nlinarith only [sq_nonneg (x-y)]
    _ ≤ 2*((2*h^2/m^2)*C^2/2)+2*y^2 :=
      add_le_add_left (mul_le_mul_of_nonneg_left res (by norm_num)) _
    _ = _ := by ring

theorem rational (rh : RiemannHypothesis) (h : ℝ) (hp : 0<h) :
    ∀ᶠ N : ℕ in atTop,∀ n : ℕ,n+2=mainDegree N → ∀j : Fin 5,∀p : ℕ,
    route j=0 → Tagged N j p → 0<common N →
    originalMean (fieldHeight N) (fun Q r=>
      (siteMass N n j p Q r/reference N p-scale (fieldHeight N) Q)^2)≤
        20*h^2+2*exp (-workScale N/12000) := by
  filter_upwards [densitySpan rh h hp,PhysicalSourceRationalCentre.original rh 1 zero_lt_one,
    fifthSourceOriginalLaw rh,MainRoutedTopOwn.topGeometry,MainRoutedTopOwn.topTagCap]
    with N span rat pop geom tags
  intro n dn j p top tag cp
  let M:=fieldHeight N
  let C:=fun Q r=>((MainRoutedRaw.rationalPoints N j p Q r).card:ℝ)
  let m:=actualReference N p
  let T:=fun Q r=>siteMass N n j p Q r
  have wid := (geom j top).1
  have point (Q r : ℕ) : MainRoutedRaw.rationalPoints N j p Q r=actualPoints N p Q r := by
    rw [MainRoutedRaw.rationalPoints,wid,actualPoints]
  obtain ⟨P,_many,_rare,whole,_exc,_grid⟩:=pop p tag.1 (tags j p tag)
  have mp : 0<m := P.positive
  have raw := (rat j p tag).2.2.1
  rw [wid] at raw
  have count : originalMean M (fun Q r=>(C Q r)^2)≤10*m^2 := by simpa only [C,point] using whole
  have a := originalMono M (fun Q r=>(T Q r/reference N p-scale M Q)^2)
      (fun Q r=>(2*h^2/m^2)*(C Q r)^2+2*(C Q r/m-scale M Q)^2)
      (fun Q hQ r hr=>centerError cp mp (span n dn j p Q r top tag hQ hr))
  rw [SamplingPrimeL1.meanAdd,originalScale,originalScale] at a
  refine a.trans ((add_le_add (mul_le_mul_of_nonneg_left count (by positivity)) (mul_le_mul_of_nonneg_left raw (by norm_num))).trans_eq ?_)
  field_simp [mp.ne'];ring

end PhysicalTopPrimeLimit
#print axioms PhysicalTopPrimeLimit.rational
