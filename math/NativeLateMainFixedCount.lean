module

public import NativeLateMainFixedTag
public import PhysicalLateMainConditional
public import NativeLateMainProxyMoment

@[expose] public section

/-! Astra 6.2. The literal fixed-tag ordinary count and its deterministic
denominator sum, on the original finite late-main word. -/
noncomputable section
namespace NativeLateMainFixedCount

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthOwnRationalPopulation (fieldHeight rationalCutoff dens nums reference)
open NativeLateMainSchedule (sourceWidth childCeiling)
open FifthIncomingNormalization (M y)
open NativeLateMainGeometry (sourceExponent childExponent)
open NativeLateMainFixedTag (rationalPoints pooled)
open NativeLateMainDenominator (siteClose referenceSite cap pointRadius)
open MainRoutedSchedule (Tagged)
open MainRoutedRational (lowEdge)
open OriginalMainCalibration (Mode)
open scoped Classical BigOperators Topology
set_option maxRecDepth 21000
set_option maxHeartbeats 9500000

def ordinary {n : ℕ} (k N : ℕ) (i : Fin 5) (p Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : Finset (ℕ×ℕ) :=
  if xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) then
    (rationalPoints k N i p Q r).filter (fun v =>
      SmoothIntervals.smooth (childCeiling k N i)
        (FifthOwnFieldCount.fieldValue n Q r f v (PhysicalFiniteSampler.decode (n+2) xs)))
  else ∅

def potential {n : ℕ} (k N : ℕ) (i : Fin 5) (p Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : ℝ :=
  ((ordinary k N i p Q r f xs).card:ℝ)

def observed {n N : ℕ} [NeZero N] (k : ℕ) (i : Fin 5) (p Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : ℝ :=
  if IsUnit (Q:ZMod N) then potential k N i p Q r f xs else 0

def atPoint (k N : ℕ) (i : Fin 5) (Q r : ℕ) (v : ℕ×ℕ) : ℝ :=
  NativeLateMainProxyMoment.density k N 1 Q r (.ordinary : PhysicalPointTest.Request (childExponent k N i)) v

def centre (k N : ℕ) (i : Fin 5) (p : ℕ) : ℝ :=
  let V:=sourceWidth k N i
  ((nums (y N) (M N) V p).card:ℝ)*(∑b∈dens V,NativeLateMainDenominator.density k N i 1 b)/(M N:ℝ)

def densitySum (k N : ℕ) (i : Fin 5) (p Q r : ℕ) :=
  ∑v∈rationalPoints k N i p Q r,atPoint k N i Q r v

def proxySum {n : ℕ} (k N : ℕ) (i : Fin 5) (p Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (x : Fin (n+2)→ℤ) :=
  ∑v∈rationalPoints k N i p Q r,NativeLateMainProxyMoment.proxy k N 1 Q r
    (.ordinary : PhysicalPointTest.Request (childExponent k N i)) f v x

def remainder {n : ℕ} (k N : ℕ) (i : Fin 5) (p Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (x : Fin (n+2)→ℤ) :=
  ∑v∈rationalPoints k N i p Q r,PhysicalLateMainConditional.residualValue (q:=1) (Q:=Q) (r:=r) k N i f v x

theorem countTape {n : ℕ} (k N : ℕ) (i : Fin 5) (p Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :
    potential k N i p Q r f xs=DyadicSearchLaw.completed
      (fun x=>proxySum k N i p Q r f x+remainder k N i p Q r f x) xs := by
  unfold potential ordinary DyadicSearchLaw.completed
  by_cases h : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
  · rw [if_pos h,if_pos h]
    simp only [proxySum,remainder]
    rw [←sum_add_distrib]
    change _=∑v∈_,_ 
    simp only [NativeLateMainProxyMoment.proxy,OriginalMainProxyRadial.read,PhysicalLateMainConditional.residualValue,
      sub_add_cancel,PhysicalPointTest.test,PhysicalSignedPhase.Test.read,
      FifthChildPointCase.value,Nat.cast_one,Int.ediv_one,FifthOwnFieldCount.fieldValue,
      childCeiling,childExponent,ScalarPopulations.ordinary]
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    apply congrArg (fun S : Finset (ℕ × ℕ) => (S.card : ℝ))
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  · simp only [if_neg h,card_empty,Nat.cast_zero]

end NativeLateMainFixedCount
