module

public import MainRoutedEarlyExcess

@[expose] public section

/-! Astra 6.2. The actual main incoming proxy sum restricted to the printed
complete rational octave, under the same literal root mark as the signed sum. -/
noncomputable section
namespace NativeMainEarlyIncomingProxy
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open FifthIncomingNormalization (M y)
open FifthIncomingAllPrimes (Incoming incomingData incomingRootGuard)
open OriginalSignedRootTape OriginalMainLocalCount
open FifthIncomingPublic (markedMean originalSampler)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 14000000
set_option maxRecDepth 19000

def points (N : ℕ) (j : Fin 5) (s q Q r : ℕ) (t : ZMod q) : Finset (ℕ×ℕ) :=
  sourcePoints q (y N) (M N) (sourceWidth N j) (lowEdge s) Q r t

def siteSum (N : ℕ) (j : Fin 5) (s q Q r : ℕ) (t : ZMod q) : ℝ :=
  ∑v∈points N j s q Q r t,MainRoutedEarlyPointPrices.pointDensity N j q Q r v

def proxySum {n : ℕ} (N : ℕ) (j : Fin 5) (s q Q r : ℕ) (t : ZMod q)
    (f : FieldIncidences.Form (n+2)) (x : Fin (n+2)→ℤ) : ℝ :=
  ∑v∈points N j s q Q r t,OriginalMainProxyRadial.read N (FifthSourceUnit.step Q r v).natAbs
    (MainRoutedEarlyResidual.request N j) (FifthChildPairAtSearch.radius N q Q r v)
    (FifthChildPointCase.value q Q r f v x)

def fails (t z : ℝ) : ℝ := if t/64 < |z-t| then 1 else 0

end NativeMainEarlyIncomingProxy
