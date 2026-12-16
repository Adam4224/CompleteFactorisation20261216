module

public import BitTapePrivateCaptureSlotLogic
public import BitTapePrivateCaptureSlotBoundsMatched

@[expose] public section

/-! The local transaction overhead is polynomial in the occupied short
packet widths. The fair callbacks retain their separately reserved prices. -/
noncomputable section
namespace BitTape.Private.Capture.Slot
open BitXCode (T num)
open TreeIO (state width)
open BitYBackend (Rate Cost)
open MainPrivateScreenScan (Caps Counts)
open BitYCost (Call)
open KalaiClassLaw (Reduced)
set_option maxRecDepth 27000
set_option maxHeartbeats 2600000

def verifyRoom (N V W C : ℕ) :=
  C+((2*N.size+2*C+FactorScan.bound N V+2)^BitYSource.exponent+50)+15*W+350

def localRoom (k N W V C : ℕ) :=
  4*span k N W V+100*W+BitYSlotControl.operationFee N+verifyRoom N V W C+1000

def base (cfg : T) (k N W V C : ℕ) :=
  bills cfg (localRoom k N W V C) (ClassCall.price k N) (Screens.price k N W)+factorBase N V W

theorem room_rate {X : ℕ→Type} (k : ℕ) {W V C : Cost X} (w : Rate 0 W) (v : Rate 0 V) (c : Rate 0 C) :
    Rate 0 (fun N x=>localRoom k N (W N x) (V N x) (C N x)) := by
  have q := Rate.bits (X:=X)
  have p := (((((Rate.c 2).left q).add ((Rate.c 2).left c)).add (FactorScan.bound_rate v)).add (.c 2)).pow BitYSource.exponent
  have t := (((c.add (p.add (.c 50))).add ((Rate.c 15).left w))).add (.c 350)
  exact (((((Rate.c 4).left (span_rate k w v)).add ((Rate.c 100).left w)).add
    BitYSlotControl.operation_rate).add t).add (.c 1000)

theorem base_rate {X : ℕ→Type} {k : ℕ} (late : 15≤k) (cfg : T)
    {W V C : Cost X} (w : Rate 0 W) (v : Rate 0 V) (c : Rate 0 C) :
    Rate 0 (fun N x=>base cfg k N (W N x) (V N x) (C N x)) := by
  let f := room_rate k w v c
  have fac := (((((Rate.bits (X:=X)).add v).add w).add (Rate.c 2))).pow FactorScan.exponent
  exact (((local_rate classPrepare classCommit f).add (ClassCall.price_rate late)).add
    (((local_rate screenPrepare screenCommit f).add (Screens.rate k w)).add
      ((local_rate factorPrepare (factorCommit cfg) f).add (Rate.c 8)))).add fac

theorem factor_fee_le {N Q r a V W C : ℕ} (q : Q.size≤C) (rr : r.size≤C) (aa : a≤N) :
    factorFee N Q r a (FactorScan.bound N V) C W ≤ verifyRoom N V W C := by
  have s := Nat.size_le_size aa
  unfold factorFee FactorScan.testPrice verifyRoom
  have hh := Nat.pow_le_pow_left
    (show N.size+Q.size+r.size+a.size+FactorScan.bound N V+2≤
      2*N.size+2*C+FactorScan.bound N V+2 by omega) BitYSource.exponent
  omega

end BitTape.Private.Capture.Slot
