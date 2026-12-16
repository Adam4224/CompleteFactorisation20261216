module

public import RoughRawPacketProjection
public import RoughSourcedProbeCursor

@[expose] public section

/-! Match the certified numeric payoff with the original stopped value on
every raw packet pair, including early factor and rejected outcomes. -/
noncomputable section
namespace RoughOldStoppedValue
open FieldIncidences (Form)
open PhysicalRationalGcd (Packet received supportedAux)
open OriginalAuxiliaryPool (FieldDraw)
open RoughFieldProbeComposition (Records value virtual setup)
open RoughReachedSetupData (raw)
open AdaptiveClassDraw (score)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open FairStoppedSuffix.Reader
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 24000

theorem withSetup_value {N n m A B b : ℕ} [NeZero N] (test : ℕ→Bool)
    (S : ℕ→ℕ→Form (n+2)) (T : ℕ→ℕ→Form (m+2))
    (F : FieldDraw→List FieldDraw→ℝ) (t : Packet A b) (ts : List (Packet B b)) :
    PhysicalRationalEarlyLaw.stoppedPay (N:=N) test S T (fun _=>1) F t ts=
    PhysicalRationalEarlyLaw.stoppedPay (N:=N) test S T (fun _=>1)
      (LatePacketStopped.withSetup (N:=N) S T F) t ts := by
  unfold PhysicalRationalEarlyLaw.stoppedPay
  cases ret : PhysicalRationalGcd.run (N:=N) test S T t ts with
  | failed => rfl
  | factor _ _ => rfl
  | row _ =>
    unfold PhysicalRationalEarlyLaw.gate
    cases main : received test t with
    | none => rfl
    | some a =>
      cases aux : supportedAux test ts with
      | none => rfl
      | some fs =>
        have completed := PhysicalRationalGcd.completed (N:=N) test S T t ts a fs main aux
        change F a fs=LatePacketStopped.withSetup (N:=N) S T F a fs
        rw [LatePacketStopped.withSetup,←completed,ret]

def rowValue {n m : ℕ} (F : FieldDraw→List FieldDraw→ℝ) (p : Records n m) : ℝ :=
  F (raw p.1) (p.2.map raw)

section Initialized
variable {k N n m : ℕ} [NeZero N] (test : ℕ→Bool)
  (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N)) (large : 64≤N.size)

theorem virtual_stopped (F : FieldDraw→List FieldDraw→ℝ) :
    virtual (k:=k) test S T large (rowValue F)=LatePacketStopped.stopped (k:=k) large test S.base.form T.base.form
      (LatePacketStopped.withSetup (N:=N) S.base.form T.base.form F) := by
  unfold virtual LatePacketStopped.stopped
  apply congrArg (PhysicalRationalEarlyLaw.one (NativeLateMainRootTape.originalSampler k N large) (M N) (n+2) N.size)
  funext t
  apply congrArg (PhysicalRationalEarlyLaw.pool (AuxiliaryActualRootLaw.sampler N large) (fieldHeight k N)
    (m+2) N.size N.size)
  funext ts
  exact (RoughRawPacketProjection.stopped_value (N:=N) test S.base.form T.base.form F t ts).trans
    (withSetup_value (N:=N) test S.base.form T.base.form F t ts)

theorem reader_virtual (score : Records n m→ℝ) :
    (setup (k:=k) test S T).mean (value score)=virtual (k:=k) test S T large score := by
  unfold virtual
  exact RoughSetupDataCursor.mean_eq (k:=k) test S T large (value score)

theorem scaled_stopped (F : FieldDraw→List FieldDraw→ℝ) (α : ℝ) (leOne : α≤1) :
    α*LatePacketStopped.stopped (k:=k) large test S.base.form T.base.form
        (LatePacketStopped.withSetup (N:=N) S.base.form T.base.form F)≤
      virtual (k:=k) test S T large (fun p=>α*rowValue F p) := by
  rw [←virtual_stopped test S T large F,←reader_virtual test S T large (rowValue F),
    ←reader_virtual test S T large (fun p=>α*rowValue F p),mul_comm α,
    ←mean_mul (setup (k:=k) test S T) _ α]
  apply PrintedDovetailRound.mean_mono
  intro o
  cases o with
  | failed => simp only [value,zero_mul,le_rfl]
  | factor d proper => simpa only [value,one_mul] using leOne
  | row p => simp only [value,mul_comm,le_rfl]

end Initialized

section Original
variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
  (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
  (S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
  (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v)))
  (pool : 0<envSize (fieldHeight k (u*v)))
  (widths : ∀i : NativeMixedLedger.FieldSlot (u*v).size,
    NativeMixedPrepared.Family.width (N:=u*v) i≤LateUniformProbeFamily.width (u*v))

abbrev originalRows : Records n m→ℝ := rowValue (LateStoppedFactorRate.rawPay S T large jp env pool widths)

theorem original_exact : (setup (k:=k) test S T).mean (value (originalRows S T large jp env pool widths))=
    LateStoppedFactorRate.probability S T large jp env pool widths test := by
  unfold LateStoppedFactorRate.probability
  rw [reader_virtual (k:=k) test S T large]
  exact virtual_stopped (k:=k) test S T large (LateStoppedFactorRate.rawPay S T large jp env pool widths)

theorem reached_probe_lower (p : Records n m) (ok : RoughSourcedProbeCursor.Certificate S T large jp env pool p)
    (following : (D : LateOpenedProbePayoff.Data k (u*v) n m)→D.Probes→FairStoppedSuffix.Reader Bool)
    (α : ℝ) (leOne : α≤1)
    (good : ∀(D : LateOpenedProbePayoff.Data k (u*v) n m) forms
      (ret : D.auxResult=.row forms) (out : D.Probes) (sep : LateUniformProbeFamily.Good D.P out),
      α*LateOpenedEpoch.factorMass (D.toTuple forms ret out sep)≤(following D out).mean score) :
    let D := RoughSourcedProbeCursor.data S T large jp env pool widths p ok
    α*originalRows S T large jp env pool widths p≤
      (RoughProbePayoffReader.run D (RoughProbeFamilyReader.run D.P test correct) (following D)).mean score := by
  let D := RoughSourcedProbeCursor.data S T large jp env pool widths p ok
  have found : originalRows S T large jp env pool widths p=LateOpenedProbePayoff.mean D := by
    have eq := RoughSourcedProbeCursor.erasure S T large jp env pool widths p ok
    have h := RoughSourcedProbeCursor.original_pay_at S T large jp env pool widths p ok
    change LateStoppedFactorRate.rawPay S T large jp env pool widths
      (LateUniformOpenedProbes.trip D.z.val) (LateUniformOpenedProbes.auxiliaryDraws D.aux)=_ at h
    rw [eq.2.2.1,eq.2.2.2.1] at h
    exact h
  change α*originalRows S T large jp env pool widths p≤_
  rw [found]
  exact RoughProbePayoffReader.lower D _ _ (RoughProbeFamilyReader.run_mean D.P test correct) α leOne (good D)

end Original
end RoughOldStoppedValue

set_option linter.hashCommand false in
#print axioms RoughOldStoppedValue.withSetup_value
set_option linter.hashCommand false in
#print axioms RoughOldStoppedValue.virtual_stopped
set_option linter.hashCommand false in
#print axioms RoughOldStoppedValue.scaled_stopped
set_option linter.hashCommand false in
#print axioms RoughOldStoppedValue.original_exact
set_option linter.hashCommand false in
#print axioms RoughOldStoppedValue.reached_probe_lower
