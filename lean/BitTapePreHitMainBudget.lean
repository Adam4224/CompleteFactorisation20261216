module

public import BitTapePreHitMain
public import BitTapePreHitMainSetup

@[expose] public section

/-! Credit obligations on actual successful endpoints only. All private
capture, pivot and solver suffixes are pinned by the finite input. -/
noncomputable section
namespace BitTape.PreHit.Main
open LateOpenedProbePayoff (Data)
open NativeMixedLedger (FieldSlot Family)
open NativeObservedArchive (PivotRows)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitPublicFinalCursor (Raw readSlotsWith)
open BitPublicPivotDebit (SourceForm pivot needed)
open BitPublicSparseReserve (pack markWidthWith)
open BitAuxiliaryNumberSchedule (mount)
open NativePhysicalPrepared (Returned)
open LateAuxiliarySchedule (fieldHeight fieldDegree)
open FifthWindowCase (mainDegree)
open BitYSparse (Entered PivotData)
open BitYBackend (Call Final)
open ReachedVerifiedFactorOutput (Factor)
open BitPublicPaidTerminal (numericalRows)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 520000
variable {k N n m : ℕ}

open Filter
open BitTape.Compact (Stack)
open BitDirectJoinedPaidAttempt (rough_reference)
open BitPublicAttempt (Ready)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)

variable (R : Draw.Block Stack) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)

section
variable [NeZero N] (r : Ready k N) (w : List Bool)

/-- The caller need not distinguish the possible endpoints in advance.
A credit uses the original word even on a late exit. -/
def Stage.Claims (s : Stage k N) (P : Prop) : Prop :=
  (∀ d t,s.Guard d t → P) ∧
  (∀ d t,s.Screen d t → P) ∧
  (∀ p : s.Panel,∀ d : Factor N,∀ t,p.piv=some (.factor d.val d.property,t) → P) ∧
  (∀ p : s.Panel,∀ d t,p.Backend d t → P)

theorem Stage.Claims.use {s : Stage k N} {P : Prop} (h : s.Claims P)
    {d : Factor N} {t : List Bool} (win : s.Win d t) : P := by
  rcases win with a|b|⟨p,c|e⟩
  · exact h.1 d t a
  · exact h.2.1 d t b
  · exact h.2.2.1 p d t c
  · exact h.2.2.2 p d t e

def Claims : Prop :=
  (∀ d : Factor N,∀ t,setup r w=some (.factor d.val d.property,t) → Quota.Credit R N k w) ∧
  (∀ p t,∀ e : setup r w=some (.row p,t),
    let u := load r rh grh e
    ∀ a v,u.probes=some (some a,v) → (u.stage a v).Claims (Quota.Credit R N k w))

theorem Claims.use (h : Claims R rh grh r w) {d : Factor N} {tail : List Bool}
    (win : Win r rh grh w d tail) : Quota.Credit R N k w := by
  rcases win with a|⟨p,t,e,q,v,probe,last⟩
  · exact h.1 d tail a
  · exact (h.2 p t e q v probe).use last

end

def Endpoints (k : ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false → BitInput.admissible N → 16≤M N →
    ∀ [NeZero N], ∃ D : ℕ,∀ w : List Bool,D≤w.length → ∀ r : Ready k N,Claims R rh grh r w

theorem budget (h : Endpoints R rh grh k) : Budget R k rh grh := by
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with N cover pos
  intro test good big env pool
  let _ : NeZero N := ⟨pos.ne'⟩
  obtain ⟨D,paid⟩ := cover test good big
  refine ⟨D,?_⟩
  intro w d tail len hit
  obtain ⟨r,win⟩ := rough rh grh pos big env pool hit
  exact Claims.use R rh grh r w (paid w len r) win

end BitTape.PreHit.Main
#print axioms BitTape.PreHit.Main.budget
