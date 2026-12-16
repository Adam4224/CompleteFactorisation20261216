module

public import BitDenseSeededState
public import BitPrivatePaidPublic
public import BitPublicPaidTerminal

@[expose] public section

/-! Pass the actual chronological private return, resident field forms
and unread suffix into the paid public continuation. -/
namespace BitDenseSeededPaidTerminal

open BitDenseSeededWatchdog (Forms auxForm auxForm_eq)
open BitPublicFinalCursor (Receipt)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open LateOpenedProbePayoff (Data)
open FifthIncomingNormalization (M)
open ReachedVerifiedFactorOutput (Factor)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8700

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (probes : D.Probes)
  (table : FieldSlot N.size→ProbeNumbers)
  (known : ∀i,table i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))
  (F : Forms N n m) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N)

def continued (A left prepare : ℕ) (tape : List Bool) : Option (Factor N) × List Bool :=
  let terminal := fun shared =>
    BitPublicPaidTerminal.finish D probes rh grh table known (auxForm D F) A shared left prepare
  ((BitPrivatePaidPublic.receive D table rh grh pos left terminal tape).map Receipt.value).getD (none,[])

def reachedFits (A left prepare : ℕ) (tape : List Bool) : Prop :=
  ∀ shared state tail, BitPrivatePaidPublic.capture D table rh grh pos tape = (some (shared,state),tail) →
    BitPublicPaidTerminal.fits D probes rh grh table known (auxForm D F) A left prepare state tail

theorem continued_eq (same : ∀i,F i=(D.P i).form) (rows : ∃ fs,D.auxResult=.row fs)
    (A left prepare C d : ℕ) (big : 16≤M N) (tape : List Bool)
    (fit : reachedFits D probes table known F rh grh pos A left prepare tape) :
    continued D probes table known F rh grh pos A left prepare tape =
      ReachedEveryProbeTable.run D probes rh grh C d tape := by
  unfold continued
  apply BitPrivatePaidPublic.receive_eq D table rh grh pos probes known left C d big tape
  intro shared state tail reached
  exact BitPublicPaidTerminal.finish_value D probes rh grh table known (auxForm D F)
    (auxForm_eq D F same) rows A shared left prepare state tail (fit shared state tail reached)

end BitDenseSeededPaidTerminal

set_option linter.hashCommand false in
#print axioms BitDenseSeededPaidTerminal.continued_eq
