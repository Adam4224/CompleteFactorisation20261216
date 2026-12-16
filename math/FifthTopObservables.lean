module

public import MainRoutedTopOwn

@[expose] public section

/-! Astra 6.2. The true summed clipped proxy and the sum of the
outer-radius densities at the very same routed rational points. -/
noncomputable section
namespace FifthTopProxyOriginal
open FifthOwnFieldCount

def siteMass (N n : ℕ) (j : Fin 5) (p Q r : ℕ) : ℝ :=
  referenceMass N n Q r (MainRoutedRaw.rationalPoints N j p Q r)

def summedProxy (N n : ℕ) (j : Fin 5) (p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) : ℝ :=
  DyadicSearchLaw.completed (FifthOwnFieldCount.proxy N n Q r 1 f (MainRoutedRaw.rationalPoints N j p Q r)) xs

end FifthTopProxyOriginal
