module

public import BitXCodeNatRec
public import BitXCodeNatBits
public import BitXCodeNatEuclid

@[expose] public section

/-! Compiler entry point for natural-number primitives. All definitions use
the canonical T.bits representation, including divisors and exponents. -/
set_option linter.hashCommand false in
#print axioms BitXCode.nat_rec
set_option linter.hashCommand false in
#print axioms BitXCode.nat_divExact
set_option linter.hashCommand false in
#print axioms BitXCode.nat_shiftLeft
set_option linter.hashCommand false in
#print axioms BitXCode.nat_shiftRight
