module

public import NativeLateMainProxyAll
public import PhysicalLateMainSigned
public import MainRoutedEarlyExcess

@[expose] public section

/-! Astra 6.2. The late main observed count on each completed marked word, with a separate zero count when setup returns a factor. -/
noncomputable section
namespace PhysicalLateMainObservation
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open FifthIncomingNormalization (M y)
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainRootTape NativeLateMainProjection
open NativeLateMainDenominator (pointRadius)
open NativeLateMainGeometry (childExponent)
open FifthIncomingPublic (BaseFamily marked)
open PhysicalPointTest (Request test)
open FifthChildPointCase (value)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000

def potential {n q : ℕ} [NeZero q] (k N : ℕ) (i : Fin 5) (s Q r : ℕ) (t : ZMod q)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : ℝ:=
  ∑v∈points k N i s q Q r t,sourcePointTest q (childCeiling k N i) Q r f t v xs

def observed {n q : ℕ} [NeZero q] (k N : ℕ) (i : Fin 5) (s Q r : ℕ) (t : ZMod q)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : ℝ:=
  if IsUnit (Q:ZMod N) then potential k N i s Q r t f xs else 0

def remainder {n q : ℕ} (k N : ℕ) (i : Fin 5) (s Q r : ℕ) (t : ZMod q)
    (f : FieldIncidences.Form (n+2)) (x : Fin (n+2)→ℤ) : ℝ:=
  ∑v∈points k N i s q Q r t,OriginalMainRootedResidual.residual N (FifthSourceUnit.step Q r v).natAbs
    (Request.ordinary (e:=childExponent k N i)) (pointRadius k N q Q r v) (value q Q r f v x)

theorem onSite {k N n q Q r M V P : ℕ} [Fact q.Prime] (i : Fin 5)
    (f : FieldIncidences.Form (n+2)) (t : ZMod q) (xs : List (Option ℤ)) (len : xs.length=n+2)
    (hit : marked Q r f t xs) (yp : FifthOwnRationalPopulation.rationalCutoff N≤P)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (v : ℕ×ℕ)
    (hv : v∈sourcePoints q (y N) M V P Q r t) :
    sourcePointTest q (childCeiling k N i) Q r f t v xs=
      (test (Request.ordinary (e:=childExponent k N i))).read (value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs)):=by
  let A := MainParentChildIncidences.tapeForm Q r f xs
  have Aeq : A=sampledForm Q r f xs := MainParentChildIncidences.onMark f t xs len hit
  have root : FieldIncidences.isRoot A q t.val := Aeq.symm ▸ hit.2.2
  have lift := @MainRoutedMarked.sourceSubset q (FifthOwnRationalPopulation.rationalCutoff N) M V P Q r yp hQ hr t
  have near : v∈childBox q (2*P) M V Q r t := @lift v hv
  have data : FifthChildAlgebra.PointData q (2*P) M V Q r t v := by
    with_reducible exact @FifthChildAlgebra.pointData q (2*P) M V Q r t hQ hr v near
  have unit := FifthChildAnyModulus.denominatorUnit data
  have slope := FifthChildAnyModulus.pointSlope data
  have div : q∣FieldIncidences.norm A v := (FieldIncidences.rootAtSlope A v unit).mpr (slope.symm ▸ root)
  have num : value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs)=FieldIncidences.norm A v/q :=
    Int.natAbs_ediv_of_dvd (Int.ofNat_dvd_left.mpr div)
  have div' : q∣FieldIncidences.norm (sampledForm Q r f xs) v := Aeq ▸ div
  rw [num,Aeq]
  unfold sourcePointTest
  simp only [hit.2.1,hit.2.2,div',not_false_eq_true,true_and,PhysicalPointTest.test,
    PhysicalSignedPhase.Test.read,ScalarPopulations.ordinary,childCeiling,NativeLateMainGeometry.childExponent]
  exact ite_cond_congr rfl

theorem decomposition {k N n q Q r : ℕ} [Fact q.Prime] (i : Fin 5) (s : ℕ)
    (f : FieldIncidences.Form (n+2)) (t : ZMod q) (xs : List (Option ℤ))
    (len : xs.length=n+2) (hit : marked Q r f t xs) (yp : y N≤lowEdge s)
    (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N)) :
    let x:=PhysicalFiniteSampler.decode (n+2) xs
    potential k N i s Q r t f xs=NativeLateMainProxyAll.proxySum k N i s q Q r t f x+remainder k N i s Q r t f x:=by
  intro x
  unfold potential NativeLateMainProxyAll.proxySum remainder
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  rw [onSite i f t xs len hit yp hQ hr v hv]
  unfold NativeLateMainProxyMoment.proxy OriginalMainProxyRadial.read
  exact (sub_add_cancel _ _).symm

end PhysicalLateMainObservation
#print axioms PhysicalLateMainObservation.decomposition
