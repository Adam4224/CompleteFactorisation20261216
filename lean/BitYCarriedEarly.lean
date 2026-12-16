module

public import BitYCertifiedSetup
public import BitYCarriedTwos

@[expose] public section

/-! Early binding of the carried prime-power arithmetic. The remaining
root phase imports these same terms through the public stage. -/
set_option maxRecDepth 24000
set_option maxHeartbeats 42000000
open BitXCode

noncomputable def YPrograms.code.KalaiTonelli.splitTwos := BitYCarried.twosCode

theorem YPrograms.correct.KalaiTonelli.splitTwos (ρ : T) :
    Realizes (Arrow RN (fun _ => RP RN RN)) KalaiTonelli.splitTwos
      YPrograms.code.KalaiTonelli.splitTwos ρ := BitYCarried.twos_rule ρ

run_meta do YCompile.certify [
  ``KalaiCarriedFactors.coefficientFactors,
  ``KalaiLocalRootCRT.moduli,
  ``KalaiLocalRootCRT.carriedWeight,
  ``KalaiPhysicalFilter.modulus,
  ``KalaiLocalRootCRT.sizeProduct,
  ``KalaiPhysicalFilter.joinAll,
  ``KalaiTonelli.root]

#print axioms YPrograms.correct.KalaiCarriedFactors.coefficientFactors
#print axioms YPrograms.correct.KalaiTonelli.root
