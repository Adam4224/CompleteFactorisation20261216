module

public import BitYSparseCheck
public import BitYCertifiedMount

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

run_meta do YCompile.certify [
  ``BitSparsePaidKrylov.observe,
  ``BitSparsePaidKrylov.replay]

#print axioms YPrograms.correct.BitSparsePaidKrylov.observe
#print axioms YPrograms.correct.BitSparsePaidKrylov.replay

/-- Check the curried arities and both counted bodies at the certificate boundary. -/
theorem BitYSparseCode.installed_kernels :
    YPrograms.code.BitSparsePaidKrylov.observe =
      BitYProbeCount.lambdas 12 BitYSparseCode.observeKernel ∧
    YPrograms.code.BitSparsePaidKrylov.replay =
      BitYProbeCount.lambdas 11 BitYSparseCode.replayKernel := by
  exact ⟨rfl,rfl⟩
#print axioms BitYSparseCode.installed_kernels
