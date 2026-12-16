module

public import RoughSetupDataCursor
public import RoughProbeFamilyReader
public import RoughProbePayoffReader

@[expose] public section

/-! Compose the exact stopped setup reader and the probe reader. The
runtime continuation receives every returned probe table. The reached
and separating predicates are used in the lower comparison. -/
noncomputable section
namespace RoughFieldProbeComposition
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open AdaptiveClassDraw (score)
open RoughInitializedSetupPacket (Accepted)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

def Reached {A : Type*} (r : Reader A) (a : A) : Prop :=
  ∃ bits tail,r.read bits=some (a,tail)

theorem mean_mono_reached {A : Type*} (r : Reader A) (f g : A→ℝ)
    (order : ∀a,Reached r a → f a≤g a) : r.mean f≤r.mean g := by
  induction r with
  | done a => exact order a ⟨[],[],rfl⟩
  | draw left right il ir =>
    have l := il (fun a ⟨bits,tail,ret⟩=>order a ⟨false::bits,tail,ret⟩)
    have r := ir (fun a ⟨bits,tail,ret⟩=>order a ⟨true::bits,tail,ret⟩)
    exact div_le_div_of_nonneg_right (add_le_add l r) (by norm_num)

abbrev Records (n m : ℕ) := Accepted n×List (Accepted m)

def value {N n m : ℕ} (v : Records n m→ℝ) : Outcome N (Records n m)→ℝ
  | .failed => 0
  | .factor _ _ => 1
  | .row data => v data

section Law
variable {k N n m : ℕ} [NeZero N] (test : ℕ→Bool)
  (S : Seed N n (M N)) (T : Seed N m (fieldHeight k N))

abbrev setup := RoughSetupDataCursor.reader (k:=k) test S T

def virtual (large : 64≤N.size) (v : Records n m→ℝ) : ℝ :=
  PhysicalRationalEarlyLaw.one (NativeLateMainRootTape.originalSampler k N large) (M N) (n+2) N.size
    (fun t=>PhysicalRationalEarlyLaw.pool (AuxiliaryActualRootLaw.sampler N large) (fieldHeight k N)
      (m+2) N.size N.size (fun ts=>value (N:=N) v (RoughSetupDataCursor.combine
        (RoughInitializedSetupPacket.finish S.base.form (RoughRationalPacketPrefix.evaluated test t.words) t.coeffs)
        (RoughInitializedSetupPool.evaluated (fun a=>RoughInitializedSetupPacket.finish T.base.form
          (RoughRationalPacketPrefix.evaluated test a.words) a.coeffs) ts))))

theorem exact_virtual (large : 64≤N.size) (next : Records n m→Reader Bool) :
    (RoughProbePayoffReader.advance (setup (k:=k) test S T) next).mean score=
      virtual (k:=k) test S T large (fun p=>(next p).mean score) := by
  calc
    _=(setup (k:=k) test S T).mean (value (fun p=>(next p).mean score)) := by
      rw [RoughProbePayoffReader.advance_mean]
      apply congrArg ((setup (k:=k) test S T).mean)
      funext result
      cases result <;> rfl
    _=_ := by
      unfold virtual
      exact RoughSetupDataCursor.mean_eq (k:=k) test S T large (value (fun p=>(next p).mean score))

end Law

section Lower
variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
  (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime)
  (S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))

abbrev Data := LateOpenedProbePayoff.Data k (u*v) n m

theorem lower
    (large : 64≤(u*v).size) (jp : 0<(u*v).size) (env : 0<envSize (M (u*v)))
    (pool : 0<envSize (fieldHeight k (u*v)))
    (widths : ∀i : NativeMixedLedger.FieldSlot (u*v).size,
      NativeMixedPrepared.Family.width (N:=u*v) i≤LateUniformProbeFamily.width (u*v))
    (next : Records n m→Reader Bool) (following : (D : Data (k:=k) (u:=u) (v:=v) (n:=n) (m:=m))→D.Probes→Reader Bool)
    (cert : Records n m→ℝ) (α : ℝ) (atMostOne : α≤1)
    (wired : ∀(head : Accepted n) (rows : List (Accepted m)) (D : Data (k:=k) (u:=u) (v:=v) (n:=n) (m:=m)),
      D.z.val=RoughReachedSetupData.tape head →
      LateUniformOpenedProbes.auxiliaryDraws D.aux=rows.map RoughReachedSetupData.raw →
      D.auxResult=.row (rows.map Accepted.field) →
      next (head,rows)=RoughProbePayoffReader.run D (RoughProbeFamilyReader.run D.P test correct) (following D) ∧
      cert (head,rows)≤α*LateOpenedProbePayoff.mean D)
    (good : ∀(D : Data (k:=k) (u:=u) (v:=v) (n:=n) (m:=m)) forms
      (ret : D.auxResult=.row forms) (out : D.Probes) (sep : LateUniformProbeFamily.Good D.P out),
      α*LateOpenedEpoch.factorMass (D.toTuple forms ret out sep)≤(following D out).mean score) :
    virtual test S T large cert≤(RoughProbePayoffReader.advance (setup test S T) next).mean score := by
  unfold virtual
  rw [←RoughSetupDataCursor.mean_eq (k:=k) test S T large (value cert),RoughProbePayoffReader.advance_mean]
  apply mean_mono_reached
  intro out reached
  cases out with
  | failed => exact le_rfl
  | factor _ _ => exact le_rfl
  | row pair =>
    obtain ⟨head,rows⟩ := pair
    obtain ⟨bits,tail,seen⟩ := reached
    have actual := (RoughSetupDataCursor.read_eq (k:=k) test S T bits).symm.trans seen
    obtain ⟨D,mainEq,auxEq,fieldEq⟩ :=
      RoughSetupDataCursor.actual_data (k:=k) test S T correct large jp env pool widths actual
    obtain ⟨runEq,le⟩ := wired head rows D mainEq auxEq fieldEq
    change cert (head,rows)≤(next (head,rows)).mean score
    rw [runEq]
    exact le.trans (RoughProbePayoffReader.lower D _ _
      (RoughProbeFamilyReader.run_mean D.P test correct) α atMostOne (good D))

end Lower
end RoughFieldProbeComposition

set_option linter.hashCommand false in
#print axioms RoughFieldProbeComposition.exact_virtual
set_option linter.hashCommand false in
#print axioms RoughFieldProbeComposition.lower
