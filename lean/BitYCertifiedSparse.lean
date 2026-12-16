module

public import BitYPacketAdapter
public import BitYSparseCore
public import BitYCertifiedKrylov

@[expose] public section

set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

noncomputable def YPrograms.code.BitSparsePaidMounted.solve : BitXCode.T :=
  BitYPacket.solveCode BitYSparseCore.coreBody

open BitXCode BitYSparseCore in
theorem YPrograms.correct.BitSparsePaidMounted.solve (ρ : T) :
    Realizes (Arrow RN fun {m} => Arrow RN fun {c} => Arrow (RMount m c) fun _ =>
      Arrow RN fun _ => Arrow (RL RB) fun _ => BitYSparseCode.RR BitYPacket.RAnswer)
      (@BitSparsePaidMounted.solve) YPrograms.code.BitSparsePaidMounted.solve ρ :=
  BitYPacket.solve_rule core_counted ρ

run_meta do YCompile.certify [
  ``BitSparsePaidTrial.trial,
  ``BitSparsePaidMounted.solve]

#print axioms YPrograms.correct.BitSparsePaidTrial.trial
#print axioms YPrograms.correct.BitSparsePaidMounted.solve
