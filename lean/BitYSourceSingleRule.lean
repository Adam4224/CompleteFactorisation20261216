module

public import BitYSourceSchedule
public import BitYSourcePaid

@[expose] public section

/-! Logical relation for the fixed prime callback. The first eleven
arguments are supplied by the screen, the last two by the prime walk. -/
namespace BitYSource
open BitXCode
abbrev SingleRule :=
  Arrow (Erased RiemannHypothesis) fun _=> Arrow (Erased CharacterAbel.GRH) fun _=>
  Arrow RN fun N=> Arrow RN fun _=> Arrow RN fun _=> Arrow RTable fun _=>
  Arrow RSchedule fun _=> Arrow RN fun {n}=> Arrow (Arrow (RF (n+2+1)) fun _=>RI) fun _=>
  Arrow (RL (RO RI)) fun _=> Arrow RI fun _=> RPrime N
end BitYSource
