module

public import BitPrepProfile

@[expose] public section

/-! At the initialized private/public boundary the meter runs only
on the captured state. Reaching the same public result uses the local
preparation ceiling in addition to the existing downstream reserves. -/
namespace BitPrepCaller
open BitDenseSeededWatchdog (Forms auxForm auxForm_eq)
open BitPublicFinalCursor (Receipt)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers)
open LateOpenedProbePayoff (Data)
open FifthIncomingNormalization (M)
open ReachedVerifiedFactorOutput (Factor)
open BitPublicPrepRate (prep)
open BitPrepDebit (paid paid_value ceiling)

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

variable {k N n m : ℕ} [NeZero N] (D : Data k N n m) (probes : D.Probes)
  (table : FieldSlot N.size→ProbeNumbers)
  (known : ∀i,table i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))
  (F : Forms N n m) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pos : 0<N)

def continued (A left pages : ℕ) (tape : List Bool) : Option (Factor N) × List Bool :=
  let terminal := fun shared state tail =>
    (paid D probes rh grh table known (auxForm D F) A shared left pages state tail).1
  ((BitPrivatePaidPublic.receive D table rh grh pos left terminal tape).map Receipt.value).getD (none,[])

def room (A left pages : ℕ) (tape : List Bool) : Prop :=
  ∀ shared state tail, BitPrivatePaidPublic.capture D table rh grh pos tape = (some (shared,state),tail) →
    ceiling D probes rh grh table known (auxForm D F) A left (prep k N pages) state tail ≤
      min left (prep k N pages)

open Filter Real IntegerInputScales

/-- The bound is uniform in the captured state, even if a later reserve fails. -/
theorem actual {k : ℕ} (late : 15 ≤ k) :
    ∀ᶠ N : ℕ in atTop, ∀ {n m : ℕ} [NeZero N] (D : Data k N n m) (out : D.Probes)
      (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a : FieldSlot N.size→ProbeNumbers)
      (known : ∀i,a i=RoughReachedSetupData.numbers (D.P i) (LateUniformProbeFamily.width N))
      (form : BitPublicPivotDebit.SourceForm D) (A shared left pages : ℕ)
      (state : ReachedPublicCursor.Private N) (bits : List Bool), 0 < pages →
      (pages:ℝ) ≤ exp ((LateAuxiliarySchedule.base k+LateAuxiliarySchedule.reserve k/16)*H N) →
      ((paid D out rh grh a known form A shared left pages state bits).2:ℝ) ≤
        exp ((2*LateAuxiliarySchedule.base k+11*LateAuxiliarySchedule.reserve k/64)*H N) := by
  filter_upwards [BitPublicPrepRate.actual late] with N budget
  intro n m inst D out rh grh a known form A shared left pages state bits pos price
  have bill := (BitPrepDebit.debit D out rh grh a known form A shared left pages state bits).1
  exact (Nat.cast_le.mpr (bill.trans (min_le_right _ _))).trans (budget pages pos price)

theorem room_of_profile (A left pages : ℕ) (tape : List Bool) (available : prep k N pages ≤ left)
    (small : ∀ shared state tail,
      BitPrivatePaidPublic.capture D table rh grh pos tape = (some (shared,state),tail) →
      let q := BitPrepProfile.profile D probes rh grh table known (auxForm D F)
        A left (prep k N pages) state tail
      q.pages ≤ pages ∧ q.coeff ≤ BitPublicPrepRate.weight k N) :
    room D probes table known F rh grh pos A left pages tape := by
  intro shared state tail reached
  have h := small shared state tail reached
  exact BitPrepProfile.adequate D probes rh grh table known (auxForm D F) A left pages
    state tail available h.1 h.2

theorem continued_eq (same : ∀i,F i=(D.P i).form) (rows : ∃ fs,D.auxResult=.row fs)
    (A left pages C d : ℕ) (big : 16≤M N) (tape : List Bool)
    (fit : BitDenseSeededPaidTerminal.reachedFits D probes table known F rh grh pos A left (prep k N pages) tape)
    (ok : room D probes table known F rh grh pos A left pages tape) :
    continued D probes table known F rh grh pos A left pages tape =
      ReachedEveryProbeTable.run D probes rh grh C d tape := by
  unfold continued
  apply BitPrivatePaidPublic.receive_eq D table rh grh pos probes known left C d big tape
  intro shared state tail reached
  rw [paid_value D probes rh grh table known (auxForm D F) A shared left pages state tail
    (ok shared state tail reached)]
  exact BitPublicPaidTerminal.finish_value D probes rh grh table known (auxForm D F)
    (auxForm_eq D F same) rows A shared left (prep k N pages) state tail (fit shared state tail reached)

end BitPrepCaller
set_option linter.hashCommand false in
#print axioms BitPrepDebit.debit
set_option linter.hashCommand false in
#print axioms BitPrepDebit.bound
set_option linter.hashCommand false in
#print axioms BitPrepCaller.continued_eq
set_option linter.hashCommand false in
#print axioms BitPrepCaller.actual
