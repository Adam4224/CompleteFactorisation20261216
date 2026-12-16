module

public import BitTapePrivateBootFull
public import BitTapePrivateCaptureRate
public import BitYPrivateMountedReserve

@[expose] public section

/-! Reconcile the physical slot charge with the existing stopped
screen reservation. The arbitrary columns parameter has a uniform
asymptotic envelope even when the cache varies with the input. -/
noncomputable section
namespace BitTape.Private.Capture.Boot
open BitXCode (T num)
open BitYCost (Call Within)
open TreeIO (state width tape)
open BitTape.Compact (bin)
open KalaiClassLaw (Reduced)
open BitTape.Probe.Cache (Load)
open BitPublicAttempt (mainIndex auxiliaryIndex)
open BitPrivateInitializedSlot (raw caps columns)
open MainPrivateScreenScan (zeroCounts)
open PrivateCanonicalProduct (PairCode)
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 120000
set_option autoImplicit false
variable {k N : ℕ} [NeZero N] (l : Load k N) (x : l.D.Probes) (u : List Bool) (I : Reduced N)

open BitYPrivate (mountedMeter joinedInvariant joinedReserve mounted_capture_quota captureSlotValue captureSlotCharge gateFee)
open BitYBackend (Rate Cost)
open PrintedScheduleCoefficient (pivot)
open BitTape.Probe.Cache (Prepared)
open Filter
open FifthIncomingNormalization (M)
open MainPrivateScreenScan (Counts)

def cols := columns k N (mainIndex N) (auxiliaryIndex k N) l.table
def meter (d : ℕ) := mountedMeter l.D x l.rh l.grh 0 0 (launchFee N) (gateFee d k N)

def All (R : Draw.Block Port) (d gain F : ℕ) : Prop :=
  ∀ I : Reduced N, ∃ n, n ≤ F ∧
    Laps N R (ctx l x u) (.ofAccepted I) (cap l)
      (captureSlotValue (sampler l) (screen l) (.ofAccepted I))
      (captureSlotCharge (sampler l) (meter l x d) (.ofAccepted I))
      (joinedInvariant (cap l)) (BitXUncut.margin N) n (raw k N) gain

variable {l x u}
theorem charge {R : Draw.Block Port} {d gain F K : ℕ} (big : 16≤ M N)
    (p : All l x u R d gain F) (h : totalLoop k N (cols l) d F ≤ K) :
    Tariff l x u R gain K := by
  intro I
  obtain ⟨n,le,a⟩ := p I
  let v := gateFee d k N
  let code := PairCode.ofAccepted I
  let pay := captureSlotCharge (sampler l) (meter l x d) code
  have quota := mounted_capture_quota l.D x l.table l.sound l.rh l.grh l.pos big 0 0 (launchFee N) v (sampler l) code
  refine ⟨pay,joinedInvariant (cap l),joinedReserve (cap l) v (launchFee N),n,
    ⟨fun i=>Nat.zero_le _,Nat.zero_le _⟩,quota,a,?_⟩
  apply le_trans _ h
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left (raw k N+1) (Nat.add_le_add_right le 2)) _) 1

theorem cost_bound (late : 15≤k) (d : ℕ) {F : ℕ→ℕ}
    (h : Rate (X:=fun _=>Unit) 0 (fun N _=>F N)) :
    ∃ K : ℕ→ℕ, Rate (X:=fun _=>Unit) (pivot k) (fun N _=>K N) ∧
      ∀ᶠ N : ℕ in atTop, ∀ c, totalLoop k N c d (F N) ≤ K N := by
  have rate : Rate (X:=fun _=>ℕ) 0 (fun N _=>F N) := by
    refine ⟨h.sign,fun η pos=>?_⟩
    filter_upwards [h.2 η pos] with N H
    exact fun _=>H ()
  exact BitTape.Public.envelope (loop_rate late d (fun _ c=>c) rate)

end BitTape.Private.Capture.Boot
#print axioms BitTape.Private.Capture.Boot.charge
