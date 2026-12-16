module

public import BitGenusAnalyticAnchorNumeric
public import BitGenusAnalyticAnchorCertificates

@[expose] public section

/-! Astra 6.2. Finite prime-prefix bound and the endpoint for the tail. -/
noncomputable section
namespace BitGenusAnalyticAnchor
open LPPPrimeProduct59 BitGenusAnalyticAnchorData

private theorem endpointSums : EndpointSums :=
  ⟨
    bitEndpoint79, weightEndpoint160,
    bitEndpoint160, weightEndpoint400,
    bitEndpoint400, weightEndpoint1400,
    bitEndpoint1400, weightEndpoint6000,
    bitEndpoint6000, weightEndpoint25000,
    bitEndpoint25000, weightEndpoint100000⟩

theorem finite (x : ℕ) (hx : x < 100000) : (1/5:ℝ) ≤ (value (primes x))^2 :=
  finite_of_endpoints endpointSums x hx

theorem anchor : (fraction (primes 100000))⁻¹ ≤ (103/5:ℝ) :=
  anchor_of_endpoints endpointSums

end BitGenusAnalyticAnchor

set_option linter.hashCommand false in
#print axioms BitGenusAnalyticAnchor.finite

set_option linter.hashCommand false in
#print axioms BitGenusAnalyticAnchor.anchor
