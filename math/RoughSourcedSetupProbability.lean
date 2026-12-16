module

public import RoughOldStoppedValue

@[expose] public section

/-! Relate the mathematical reader that attaches reachable evidence to
the direct setup and probe cursor that receives that evidence from its match. -/
noncomputable section
namespace RoughSourcedSetupProbability
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open RoughFieldProbeComposition (Records Reached value virtual setup mean_mono_reached)
open RoughSourcedProbeCursor (Certificate certify data)
open RoughOldStoppedValue (originalRows)
open AdaptiveClassDraw (score)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 25000

variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
  (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
  (S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
  (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v)))
  (pool : 0<envSize (fieldHeight k (u*v)))
  (widths : ∀i : NativeMixedLedger.FieldSlot (u*v).size,
    NativeMixedPrepared.Family.width (N:=u*v) i≤LateUniformProbeFamily.width (u*v))

abbrev DType := LateOpenedProbePayoff.Data k (u*v) n m

include correct in
theorem certReached {p : Records n m} (h : Reached (setup (k:=k) test S T) (.row p)) :
    Certificate S T large jp env pool p := by
  obtain ⟨bits,tail,got⟩ := h
  exact certify test correct S T large jp env pool ((RoughSetupDataCursor.read_eq (k:=k) test S T bits).symm.trans got)

def modeledNext (following : (D : DType (k:=k) (u:=u) (v:=v) (n:=n) (m:=m))→D.Probes→Reader Bool)
    (p : Records n m) : Reader Bool :=
  if h : Reached (setup (k:=k) test S T) (.row p) then
    let D := data S T large jp env pool widths p (certReached test correct S T large jp env pool h)
    RoughProbePayoffReader.run D (RoughProbeFamilyReader.run D.P test correct) (following D)
  else .done false

def reader (following : (D : DType (k:=k) (u:=u) (v:=v) (n:=n) (m:=m))→D.Probes→Reader Bool) : Reader Bool :=
  RoughProbePayoffReader.advance (setup (k:=k) test S T)
    (modeledNext test correct S T large jp env pool widths following)

theorem read_eq (following : (D : DType (k:=k) (u:=u) (v:=v) (n:=n) (m:=m))→D.Probes→Reader Bool)
    (after : (D : DType (k:=k) (u:=u) (v:=v) (n:=n) (m:=m))→D.Probes→List Bool→Option (Bool×List Bool))
    (agrees : ∀D t bs,(following D t).read bs=after D t bs) (bits : List Bool) :
    (reader test correct S T large jp env pool widths following).read bits=
      RoughSourcedProbeCursor.run test correct S T large jp env pool widths after bits := by
  have since : (setup (k:=k) test S T).read bits=RoughSourcedProbeCursor.initial (k:=k) test S T bits :=
    RoughSetupDataCursor.read_eq test S T bits
  rw [reader,RoughProbePayoffReader.advance,execute_bind,since]
  unfold RoughSourcedProbeCursor.run RoughSourcedProbeCursor.dispatch RoughSourcedProbeCursor.dispatchReached
  symm
  split
  · rename_i ret
    rw [ret]
  · rename_i ret
    rw [ret]; rfl
  · rename_i ret
    rw [ret]; rfl
  · rename_i p tail ret
    have reached : Reached (setup (k:=k) test S T) (.row p) := ⟨bits,tail,since.trans ret⟩
    simp only [ret,modeledNext,dif_pos reached,RoughProbePayoffReader.run]
    let ok := certReached test correct S T large jp env pool reached
    have read := RoughSourcedProbeCursor.capture test correct S T large jp env pool widths p ok
      after following agrees tail
    have accepted := (RoughSourcedProbeCursor.erasure S T large jp env pool widths p ok).2.2.2.2
    simp only [accepted] at read ⊢
    exact read.symm

theorem lower (following : (D : DType (k:=k) (u:=u) (v:=v) (n:=n) (m:=m))→D.Probes→Reader Bool)
    (α : ℝ) (leOne : α≤1)
    (good : ∀(D : DType (k:=k) (u:=u) (v:=v) (n:=n) (m:=m)) forms
      (ret : D.auxResult=.row forms) (out : D.Probes) (sep : LateUniformProbeFamily.Good D.P out),
      α*LateOpenedEpoch.factorMass (D.toTuple forms ret out sep)≤(following D out).mean score) :
    α*LateStoppedFactorRate.probability S T large jp env pool widths test≤
      (reader test correct S T large jp env pool widths following).mean score := by
  let F := LateStoppedFactorRate.rawPay S T large jp env pool widths
  let cert := fun p : Records n m=>α*originalRows S T large jp env pool widths p
  have low : α*LateStoppedFactorRate.probability S T large jp env pool widths test≤
      virtual (k:=k) test S T large cert :=
    RoughOldStoppedValue.scaled_stopped test S T large F α leOne
  apply low.trans
  rw [←RoughOldStoppedValue.reader_virtual (k:=k) test S T large cert,reader,RoughProbePayoffReader.advance_mean]
  apply mean_mono_reached
  intro out reached
  cases out with
  | failed => exact le_rfl
  | factor _ _ => exact le_rfl
  | row p =>
    change cert p≤(modeledNext test correct S T large jp env pool widths following p).mean score
    rw [modeledNext,dif_pos reached]
    exact RoughOldStoppedValue.reached_probe_lower test correct S T large jp env pool widths p
      (certReached test correct S T large jp env pool reached) following α leOne good

end RoughSourcedSetupProbability

set_option linter.hashCommand false in
#print axioms RoughSourcedSetupProbability.read_eq
set_option linter.hashCommand false in
#print axioms RoughSourcedSetupProbability.lower
