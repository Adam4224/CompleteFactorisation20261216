module

public import BitYRowsRate

@[expose] public section

/-! Charge only evaluation of a reached callback. Its return value is
already fixed by the certified outer run. Keep the exact driver receipt
to bound both levels of the probe lookups. -/
namespace BitYSetup
open BitXCode BitYCost BitYFamily BitYProbeCount BitYProbe
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
noncomputable section
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open BitDenseSeededWatchdog (Runtime)
open BitProbePaidLoops (Run)



variable {k N n m B : ℕ} [NeZero N] {D : Data k N n m} {p : Records n m}
  {size : p.2.length=N.size} {same : ∀ i, recordForm p size i=(D.P i).form}
  {ok : Correct} {bits : List Bool} {r t ρ : T}

def Reached (size : p.2.length=N.size) (same : ∀ i, recordForm p size i=(D.P i).form)
    (ok : Correct) (bits : List Bool) (r t ρ : T) (B : ℕ) :=
  let q := probed size same ok 0 bits
  Installed p size r (cost N n m N.size (250*(N.size+1)^2)) (250*(N.size+1)^2) →
  ∀ x xs u w, q.1=some (some x,xs) →
    Lookups (Q D.P) (access N.size+15) x u → RL RB xs w →
    Eval (driver reportProgram) (ctx N n m r ρ 0 bits) (accepted u w q.2) →
    ∃ y, NextCalls t u (σ N n m r) w y B

theorem finish_visits {α : Type} {R : Rel α} {q : Run α} {v go : T}
    (h : RRun R q v)
    (more : ∀ x xs u w, q.1=some (some x,xs) → v=accepted u w q.2 →
      R x u → RL RB xs w → ∃ y, Within go (chargedEnv v go ρ) y B) :
    ∃ y, Within (finish go) (chargedEnv v go ρ) y (B+30) := by
  obtain ⟨_,_,rfl,h,rfl⟩ := h
  rcases q with ⟨_|⟨_|b,last⟩,fee⟩
  · change _ = T.nil at h
    subst_vars
    exact ⟨_,((Within.no Within.arg.left Within.literal).mk Within.arg.right).mono (by omega)⟩
  · obtain ⟨_,rfl,_,w,rfl,hv,hw⟩ := h
    change _ = T.nil at hv
    subst_vars
    exact ⟨_,((Within.yes Within.arg.left
      ((Within.no Within.arg.left.left.left Within.arg.left.left).mk Within.literal)).mk
      Within.arg.right).mono (by omega)⟩
  · obtain ⟨_,rfl,_,w,rfl,⟨x,rfl,hx⟩,hw⟩ := h
    obtain ⟨y,e⟩ := more b last x w rfl rfl hx hw
    exact ⟨_,((Within.yes Within.arg.left
      ((Within.yes Within.arg.left.left.left e).mk Within.literal)).mk
      Within.arg.right).mono (by omega)⟩

theorem visits (h : Layout N n m r 0 bits t ρ)
    (paid : Reached size same ok bits r t ρ B)
    {z : ℕ} {v : T} (run : Within (driver reportProgram) (ctx N n m r ρ 0 bits) v z)
    (rel : RRun (Lookups (Q D.P) (access N.size+15)) (probed size same ok 0 bits) v)
    (tab : Installed p size r (cost N n m N.size (250*(N.size+1)^2)) (250*(N.size+1)^2)) :
    ∃ y, Within body ρ y (z+(N.size+2)^BitYSeed.exp sizeFast+1000+B) := by
  have go : ∀ x xs u w, (probed size same ok 0 bits).1=some (some x,xs) →
      v=accepted u w (probed size same ok 0 bits).2 →
      Lookups (Q D.P) (access N.size+15) x u → RL RB xs w →
      ∃ y, Within callback (chargedEnv v callback ρ) y (B+300) := by
    rintro x xs u w e rfl hx hw
    obtain ⟨y,call⟩ := paid tab x xs u w e hx hw run.value
    exact ⟨_,next_counted h call _⟩
  obtain ⟨y,e⟩ := finish_visits rel go
  exact ⟨y,(Within.app .lam (prepare h run) e).mono (by omega)⟩

end
end BitYSetup
#print axioms BitYSetup.visits
