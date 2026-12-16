module

public import NativeLateMainPhysicalWeights
public import NativeLateMainAccepted
public import NativeJointRoutedBound
public import NativeRoutedRelativeEnergy
import all FifthIncomingPublic
import all NativeWeightedRoutedTail

@[expose] public section

/-! Astra 6.2. Actual denominator weighting on the native complete late main
incoming populations, with the original sampler and accepted mark laws. -/
noncomputable section
namespace NativeLateMainProjection

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming 
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainRootTape NativeLateMainDenominator
open NativeLateMainPoolPrices
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open FifthIncomingNormalization (M y)
open FifthOwnRationalPopulation (mesh meshRanges)
open FifthIncomingPublic (markedMean)
open NativeWeightedPooledCentre (primeBias)
open NativeWeightedRoutedTail (numerator denominator center discrepancy)
open NativeWeightedRationalPoints (weighted)
open scoped Classical BigOperators Topology
open private scaleLower from NativeWeightedRoutedTail
open private markedMono markedScale markedAdd from FifthIncomingPublic
set_option maxRecDepth 19000
set_option maxHeartbeats 8000000

local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def points (k N : ℕ) (i : Fin 5) (s q Q r : ℕ) (t : ZMod q) :=
  sourcePoints q (y N) (M N) (sourceWidth k N i) (lowEdge s) Q r t

def weightedSum (k N : ℕ) (i : Fin 5) (s q Q r : ℕ) (t : ZMod q) :=
  ∑v∈points k N i s q Q r t,density k N i q v.2

def densitySum (k N : ℕ) (i : Fin 5) (s q Q r : ℕ) (t : ZMod q) :=
  ∑v∈points k N i s q Q r t,
    FixedContentBand.dens (NativeLateMainGeometry.childExponent k N i) ⌊pointRadius k N q Q r v⌋₊ 1

def scale (k N : ℕ) (i : Fin 5) (s q : ℕ) :=
  cap k N i q*center q (y N) (M N) (sourceWidth k N i) (lowEdge s) (normalizedWeight k N i q)

def reserve (N : ℕ) := 2*OriginalScalarScoreTypical.delta N

theorem exactScale {k N s q : ℕ} {i : Fin 5} (hp : 0<cap k N i q) :
    scale k N i s q=(∑b∈denominator (sourceWidth k N i),density k N i q b)*
      (((numerator q (y N) (M N) (sourceWidth k N i) (lowEdge s)).card:ℝ)/q.totient)/(M N:ℝ) := by
  unfold scale center NativeWeightedPooledCentre.scale
  rw [show ∀x a b : ℝ,cap k N i q*(x*a/b)=(cap k N i q*x)*a/b by intros;ring,mul_sum]
  have eq : (∑b∈denominator (sourceWidth k N i),cap k N i q*normalizedWeight k N i q b)=
      ∑b∈denominator (sourceWidth k N i),density k N i q b :=
    sum_congr rfl (fun b _=>by
      unfold normalizedWeight
      field_simp [hp.ne'])
  rw [eq]

theorem weightedEq {k N s q Q r : ℕ} {i : Fin 5} (t : ZMod q) (hp : 0<cap k N i q) :
    weightedSum k N i s q Q r t=
      cap k N i q*weighted (points k N i s q Q r t) (normalizedWeight k N i q) := by
  unfold weightedSum weighted
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  unfold normalizedWeight
  field_simp [hp.ne']

theorem scaleBound {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀i s,Bands N i s → ∀q : Incoming k N,q.val≤childCeiling k N i →
      let m := sourceReference q.val (y N) (M N) (sourceWidth k N i) (lowEdge s)
      0<m ∧ 0<cap k N i q.val ∧ 0<scale k N i s q.val ∧
      cap k N i q.val*m/4≤scale k N i s q.val := by
  filter_upwards [weights late rh,poolFloor late rh grh,actualGuards late] with N wt ref guard
  intro i s hs q hq m
  obtain ⟨cp,wd⟩ := wt i s hs q hq
  have mp : 0<m := (exp_pos _).trans_le (ref i s hs q hq)
  have M0 := (by decide : 0<32).trans_le (guard i s hs).fieldLarge
  have c := scaleLower q.val (y N) (M N) (sourceWidth k N i) (lowEdge s) (normalizedWeight k N i q.val)
    (1/4) (by norm_num) (incomingData q).1.pos M0 (fun b h=>(wd b h).1)
  have d := mul_le_mul_of_nonneg_left c cp.le
  change (cap k N i q.val)*((1/4:ℝ)*m)≤scale k N i s q.val at d
  have e : cap k N i q.val*m/4≤scale k N i s q.val := (by ring : cap k N i q.val*m/4=cap k N i q.val*((1/4:ℝ)*m)).le.trans d
  exact ⟨mp,cp,(div_pos (mul_pos cp mp) (by norm_num)).trans_le e,e⟩

theorem densityCompare {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀i s,Bands N i s → ∀q : Incoming k N,q.val≤childCeiling k N i →
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t : ZMod q.val,
      |densitySum k N i s q.val Q r t-weightedSum k N i s q.val Q r t|≤
        reserve N*weightedSum k N i s q.val Q r t := by
  filter_upwards [pointClose late rh] with N near
  intro i s hs q hq Q hQ r hr t
  unfold densitySum weightedSum
  rw [←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro v hv
  exact near i s hs q hq Q hQ r hr t v hv

def weightedGap (k N : ℕ) (i : Fin 5) (s q Q r : ℕ) (t : ZMod q) :=
  weightedSum k N i s q Q r t-scale k N i s q*primeBias (M N) Q

def densityGap (k N : ℕ) (i : Fin 5) (s q Q r : ℕ) (t : ZMod q) :=
  densitySum k N i s q Q r t-scale k N i s q*primeBias (M N) Q

theorem weightedEnergy {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀i s,Bands N i s → ∀q : Incoming k N,q.val≤childCeiling k N i →
      ∀n,n+2=mainDegree N → ∀(large : 64≤N.size)
      (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      let u := originalSampler k N large
      let c := scale k N i s q.val
      0<c ∧ markedMean u (M N) f (fun Q r t _=>(weightedGap k N i s q.val Q r t)^2)≤
        192*c^2/(mesh N:ℝ)^2 := by
  filter_upwards [NativeLateMainMark.original late rh,NativeLateMainWeightedRational.energy late rh grh,
    weights late rh,scaleBound late rh grh] with N mark rational wt scale
  intro i s hs q hq n d large f u c
  let V := sourceWidth k N i
  let P := lowEdge s
  let m := sourceReference q.val (y N) (M N) V P
  let C := cap k N i q.val
  let w := normalizedWeight k N i q.val
  let J := (mesh N:ℝ)
  let X := discrepancy q.val (y N) (M N) V P w
  obtain ⟨m0,C0,c0,comp⟩ := scale i s hs q hq
  change C*m/4≤c at comp
  have h := (mark n d q large f).2.2 (fun Q r t=>(X Q r t)^2) (fun _ _ _ _ _ _=>sq_nonneg _)
  have b := rational i s hs q hq w (fun b hb=>((wt i s hs q hq).2 b hb).2)
  have eq : (fun Q r (t : ZMod q.val) (_ : List (Option ℤ))=>(weightedGap k N i s q.val Q r t)^2)=
      fun Q r t _=>C^2*(X Q r t)^2 := by
    funext Q r t _
    rw [weightedGap,weightedEq t C0]
    change (C*weighted (points k N i s q.val Q r t) w-
      C*center q.val (y N) (M N) V P w*primeBias (M N) Q)^2=_
    dsimp only [X,discrepancy,points]
    ring
  refine ⟨c0,?_⟩
  rw [eq,markedScale]
  have cs := pow_le_pow_left₀ (div_nonneg (mul_nonneg C0.le m0.le) (by norm_num : (0:ℝ)≤4)) comp 2
  have hb := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left b (by norm_num))) (sq_nonneg C)
  change _≤C^2*(3*(4*m^2/J^2)) at hb
  exact hb.trans (calc
    _ = 192*((C*m/4)^2/J^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right cs (sq_nonneg J)) (by norm_num)
    _ = _ := by ring)

end NativeLateMainProjection
