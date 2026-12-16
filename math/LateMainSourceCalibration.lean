module

public import LateMainSourceRationalCompare
public import LateMainSourceDensityRatio
public import NativeLateMainFixedCentre
public import NativeLateMainProjection
public import DisplayedIncomingDensityFloor
import all DisplayedIncomingDensityFloor
import all MainRoutedEarlyNormalization

@[expose] public section

/-! Astra 6.2. Exact parent weights and calibration of the complete
late marked source octave, uniformly across all five routed widths. -/
noncomputable section
namespace LateMainSourceCalibration
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open NativeLateMainSchedule (sourceWidth childCeiling actualGuards)
open NativeLateMainIncoming (Incoming incomingData)
open NativeLateMainFixedCount (centre)
open LateMainSourceRationalCompare (reference)
open NativeLateMainDenominator (density normalizedWeight cap)
open NativeLateMainProjection (scale)
open NativeWeightedRoutedTail (denominator)
open FifthOwnRationalPopulation (dens nums)
open private centerBound from DisplayedIncomingDensityFloor
open private tagAtMost from MainRoutedEarlyNormalization
open scoped Classical Topology BigOperators
set_option maxHeartbeats 11000000
set_option maxRecDepth 19500

def parentWeight (k N : ℕ) (i : Fin 5) (s p : ℕ) : ℝ :=
  1/(((sourcePrimes (lowEdge s)).card:ℝ)*centre k N i p)

def ceilingWeight (k N : ℕ) (i : Fin 5) (s : ℕ) (h : (sourcePrimes (lowEdge s)).Nonempty) : ℝ :=
  (sourcePrimes (lowEdge s)).sup' h (parentWeight k N i s)

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (s : ℕ),Bands N i s →
    ∀q : Incoming k N,q.val≤childCeiling k N i →
      ∃hn : (sourcePrimes (lowEdge s)).Nonempty,
      let a:=ceilingWeight k N i s hn
      let c:=scale k N i s q.val
      0<a ∧ 0<c ∧ a*c≤(D N)^(130:ℝ)/(q.val:ℝ) ∧
      ∀p∈sourcePrimes (lowEdge s),0<centre k N i p ∧ parentWeight k N i s p≤a := by
  filter_upwards [LateMainSourceRationalCompare.actual late rh,LateMainSourceDensityRatio.actual late rh,
    NativeLateMainFixedCentre.pointwise late rh,NativeLateMainProjection.scaleBound late rh grh,
    NativeLateMainDenominator.weights late rh,MainRoutedTopNormalization.bandTags,actualGuards late,
    Dtop.eventually_ge_atTop (512:ℝ),geometry] with N own ratios total positive weight tags guard big geo
  intro i s band q qc
  let P:=lowEdge s
  let V:=sourceWidth k N i
  let m:=sourceReference q.val (y N) (M N) V P
  let d:=density k N i 1 V
  let e:=density k N i q.val V
  let c:=scale k N i s q.val
  let l:=((sourcePrimes P).card:ℝ)
  let qR:ℝ:=q.val
  obtain ⟨hn,tag⟩:=tags i s band
  let a:=ceilingWeight k N i s hn
  have qp := (incomingData q).1.pos
  have q0 : 0<qR := Nat.cast_pos.mpr qp
  have Mp : 0<M N := (by decide : 0<32).trans_le (guard i s band).fieldLarge
  have lp : 0<l := Nat.cast_pos.mpr (card_pos.mpr hn)
  have Dp := zero_lt_one.trans_le geo.1
  obtain ⟨d0,e0,eU⟩:=ratios i s q.val band qp qc
  obtain ⟨m0,b0,c0,_⟩:=positive i s band q qc
  have pData (p : ℕ) (hp : p∈sourcePrimes P) :=
    total i p (tag p hp).1
  have t0 (p : ℕ) (hp : p∈sourcePrimes P) : 0<centre k N i p :=
    (half_pos (mul_pos (pData p hp).1 d0)).trans_le (pData p hp).2.2.1
  have aU (p : ℕ) (hp : p∈sourcePrimes P) : parentWeight k N i s p≤a :=
    le_sup' (parentWeight k N i s) hp
  obtain ⟨p,hp,eqa⟩ := exists_mem_eq_sup' hn (parentWeight k N i s)
  change a=parentWeight k N i s p at eqa
  let u:=reference k N i p
  have u0 : 0<u := (pData p hp).1
  have a0 : 0<a := by
    rw [eqa]
    exact div_pos zero_lt_one (mul_pos lp (t0 p hp))
  refine ⟨hn,a0,c0,?_,fun p hp=>⟨t0 p hp,aU p hp⟩⟩
  have acap : a≤1/(l*(u*d/2)) := by
    rw [eqa]
    apply one_div_le_one_div_of_le (mul_pos lp (half_pos (mul_pos u0 d0)))
    exact mul_le_mul_of_nonneg_left (pData p hp).2.2.1 lp.le
  have g := guard i s band
  have tagCount (v : ℕ) :
      ((tagNumerators q.val (y N) (M N) V v).card:ℝ)*(dens V).card/(M N:ℝ)≤reference k N i v :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tagAtMost q.val (y N) (M N) V v)) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have mU : qR*m≤l*(64*u) := by
    change (q.val:ℝ)*sourceReference q.val (y N) (M N) V P≤_
    rw [MainRoutedPoolPrices.poolByTag qp Mp g.tagAboveSmooth]
    change (∑v∈sourcePrimes P,((tagNumerators q.val (y N) (M N) V v).card:ℝ)*(dens V).card/(M N:ℝ))≤_
    calc
      _ ≤ ∑v∈sourcePrimes P,64*u := sum_le_sum (fun v hv=>(tagCount v).trans (own i s v p band hv hp))
      _ = _ := by simp only [sum_const,nsmul_eq_mul,l]
  have wU (z : ℕ) (hz : z∈denominator V) : normalizedWeight k N i q.val z≤1 :=
    (le_abs_self _).trans (((weight i s band q qc).2 z hz).2)
  have cU : c≤4*m*e := by
    have w := centerBound (Y:=y N) (P:=P) (incomingData q).1 Mp (normalizedWeight k N i q.val) wU
    have bound := mul_le_mul_of_nonneg_left w b0.le
    change c≤cap k N i q.val*(2*m) at bound
    exact bound.trans_eq (by change (2*e)*(2*m)=4*m*e;ring)
  apply (le_div_iff₀ q0).mpr
  have ee : 0≤(D N)^(129:ℝ) := rpow_nonneg Dp.le _
  have mc : 4*(qR*m)*e≤4*(l*(64*u))*((D N)^(129:ℝ)*d) :=
    mul_le_mul (mul_le_mul_of_nonneg_left mU (by norm_num)) eU e0.le
      (mul_nonneg (by norm_num) (mul_nonneg lp.le (mul_nonneg (by norm_num) u0.le)))
  calc
    (a*c)*qR ≤ (a*(4*m*e))*qR :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cU a0.le) q0.le
    _ = a*(4*(qR*m)*e) := by ring
    _ ≤ (1/(l*(u*d/2)))*(4*(l*(64*u))*((D N)^(129:ℝ)*d)) :=
      mul_le_mul acap mc (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg q0.le m0.le)) e0.le)
        (one_div_nonneg.mpr (mul_nonneg lp.le (half_pos (mul_pos u0 d0)).le))
    _ = 512*(D N)^(129:ℝ) := by field_simp [lp.ne',u0.ne',show d≠0 from d0.ne'] <;> ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right big ee
      exact h.trans_eq (by
        nth_rw 1 [←rpow_one (D N)]
        rw [←rpow_add Dp]
        norm_num)

end LateMainSourceCalibration
set_option linter.hashCommand false in
#print axioms LateMainSourceCalibration.actual
