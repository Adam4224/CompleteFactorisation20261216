module

public import BitGenusAnalyticAnchored
public import BitGenusAnalyticAnchor

@[expose] public section

/-! Astra 6.2. The prime-product input for the actual conductor is
proved by the elementary tail estimate and checked finite data. -/

namespace BitGenusAnalyticPrimeProductUnconditional

theorem input : LPPActualConductorSharp.PrimeProductInput :=
  BitGenusAnalyticAnchored.input BitGenusAnalyticAnchor.finite BitGenusAnalyticAnchor.anchor

end BitGenusAnalyticPrimeProductUnconditional

set_option linter.hashCommand false in
#print axioms BitGenusAnalyticPrimeProductUnconditional.input
