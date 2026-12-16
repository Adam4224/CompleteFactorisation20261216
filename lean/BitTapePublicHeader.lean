module

public import BitTapePackQueueData
public import BitTapeProbeCacheFlag
public import BitTapePreHitMainStage

@[expose] public section

/-! Public pivot contract at the retained private log. The list of
labels is consumed in order, forwarding only the untouched suffix. -/
noncomputable section
namespace BitTape.Public
open BitTape.Probe.Cache (Load Prepared packet)
open BitTape.Opening (limit)
open BitTape.Packing
open BitYBackend (Rate)
open BitAuxiliaryNumberSchedule (mount)
open BitPublicPivotDebit (needed)
open LateAuxiliarySchedule (base charge)
open TreeIO (width)
open Filter
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1600000

def Valid (B : Draw.Block Queue.Port) (k N M K : ℕ) :=
  NativeLiteralPrimeTest.test N=false → BitInput.admissible N → 16≤FifthIncomingNormalization.M N →
  ∀ [NeZero N] (l : Load k N) (x : l.D.Probes) (u bits : List Bool),
    u.length ≤ limit k N → Prepared l x u →
    ∀ (p : (l.stage x bits).Panel) {o tail}, p.piv=some (o,tail) →
      ∃ a, p.middle=a++tail ∧
        B.Exec (Queue.initial (packet l x u) (needed (k:=k) (N:=N) (BitAuxiliaryNumberSchedule.mount k N) p.log))
          (Queue.output (packet l x u) o) a K ∧
        (∀ ws, o=.row ws → ∀ r∈ws,width (pivotTree r) ≤ M)

def Paid (B : Draw.Block Queue.Port) (k : ℕ) :=
  ∃ M K : ℕ → ℕ, Rate (X:=fun _=>Unit) 0 (fun N _=>M N) ∧
    Rate (X:=fun _=>Unit) (base k + charge k) (fun N _=>K N) ∧
    ∀ᶠ N : ℕ in atTop, Valid B k N (M N) (K N)

end BitTape.Public
#print axioms BitTape.Public.Paid
